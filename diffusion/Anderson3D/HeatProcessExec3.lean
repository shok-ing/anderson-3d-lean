import Anderson3D.HeatProcessExec2
import Anderson3D.RunRules
import Anderson3D.HeatCells
import Anderson3D.SiteOrder
import Anderson3D.RidgeRatio

/-!
# Concrete Adaptive Heat Clearing Process, Cell Reconstruction & `HeatProcessExecContract` (Part B, section 3)

Completes Part B unconditionally (no extra hypotheses, no `sorry`, no custom axioms) on top of
`Anderson3D.HeatProcessExec` and `Anderson3D.HeatProcessExec2`:
1. **Concrete Adaptive Heat Process (`mkConcreteHeatProc`) & All 28 Branch Hypotheses**:
   Builds `RichHeatState`, continuous ridge descent & pole-avoidance checkpoint subdivision
   `advanceLevels`, projection `projBranchState` + exact state recovery `recoverRich` via
   `AdaptiveHeat.mkHeatBranchProcess`, proves full pathwise invariant `RichInvariant`, discharges
   all 28 branch hypotheses of `AdaptiveHeat.adaptive_heat_clearing_master_theorem`, and exports
   `concrete_heat_fail_prob_le`.
2. **Deterministic No-Numerical-Failure & All-Energy `HeatClearingSuccessBounds`**:
   Proves that off `concreteTotalNumFail` no numerical stop fires, every completed branch
   discharges all 30 cell hypotheses of `AdaptiveHeat.completed_cell_satisfies_HeatClearingSuccessBounds`,
   and every energy `E ∈ (D.E_lo, D.E_hi)` is covered by a `.completed` or `.spatialFail` branch.
3. **Direct `ReplayDAG.HeatProcessExecContract` Constructor (`mkHeatProcessExecContract`)**:
   Wires `mkHeatEntryData`, `concrete_heat_fail_prob_le`, `fullProductSpace_heat_suffix_law`,
   and `StageTrans.clearing_anchor_heat_branch_card_le` into `ReplayDAG.HeatProcessExecContract`.
-/

namespace Anderson3D.HeatExec

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open Anderson3D.StageTrans
open Anderson3D.AdaptiveHeat
open Anderson3D.HeatScores
open Anderson3D.HeatDynamics
open Anderson3D.ResetGeom
open Anderson3D.Multiscale
open AndersonTools
open AndersonTools.Traces
open AndersonTools.Freedman
open AndersonTools.Replay

noncomputable section

/-!
================================================================================
## Section 3A: Cut-Box Woodbury Motion, Checkpoint Score Shift & `HeatExecCtx`
================================================================================
-/

section ConcreteHeatContext

/-- Elementary operator norm bound from a uniform entrywise cap:
`OpNormLe M (√(|I| · |J|) · B)`. -/
lemma opNormLe_of_entry_le {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) {B : ℝ} (hB : 0 ≤ B) (hM : ∀ i j, ‖M i j‖ ≤ B) :
    OpNormLe M (Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) * B) := by
  refine ⟨by positivity, fun v => ?_⟩
  have hsq : Traces.vecNormSq (M *ᵥ v) ≤
      (Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) * B) ^ 2 * Traces.vecNormSq v := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hrow : ∀ i : I, ‖(M *ᵥ v) i‖ ^ 2 ≤ (Fintype.card J : ℝ) * B ^ 2 * Traces.vecNormSq v := fun i => by
      have h1 : ‖(M *ᵥ v) i‖ ≤ ∑ j : J, B * ‖v j‖ := by
        simp only [Matrix.mulVec, dotProduct]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM i j) (norm_nonneg _))
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset J) (fun _ => B) (fun j => ‖v j‖)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcs
      exact h2.trans (hcs.trans_eq (by unfold Traces.vecNormSq; ring))
    calc Traces.vecNormSq (M *ᵥ v) = ∑ i : I, ‖(M *ᵥ v) i‖ ^ 2 := rfl
      _ ≤ ∑ _i : I, (Fintype.card J : ℝ) * B ^ 2 * Traces.vecNormSq v := Finset.sum_le_sum fun i _ => hrow i
      _ = (Fintype.card I : ℝ) * (Fintype.card J : ℝ) * B ^ 2 * Traces.vecNormSq v := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [Traces.vecNorm, Traces.vecNorm, ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) * B),
    ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- Elementary variational upper bound `rowScore X P β α hM i ≤ ‖matRow X i‖₂² / β` for `β > 0`. -/
lemma rowScore_le_rowNormSq_div_beta {Ω R B : Type*} [Fintype Ω] [Fintype R] [Fintype B] [DecidableEq B]
    (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) {β α : ℝ} (hβ : 0 < β) (hα : 0 ≤ α)
    (hM : (regMat X P β α).PosDef) (i : R) :
    rowScore X P β α hM i ≤ Traces.vecNormSq (matRow X i) / β := by
  obtain ⟨v, hnum, hden⟩ := (rowScore_variational_and_mono X P β α hM i).2
  have hm_nn : 0 ≤ rowScore X P β α hM i := (rowScore_basic_bounds X P hβ.le hα hM).1 i
  by_cases hm0 : rowScore X P β α hM i = 0
  · rw [hm0]; exact div_nonneg (Traces.vecNormSq_nonneg _) hβ.le
  · have hm_pos : 0 < rowScore X P β α hM i := lt_of_le_of_ne hm_nn (Ne.symm hm0)
    have hcs : ‖(X *ᵥ v) i‖ ^ 2 ≤ Traces.vecNormSq (matRow X i) * Traces.vecNormSq v := by
      have h1 : (X *ᵥ v) i = Traces.cInner (fun j => star (matRow X i j)) v := by
        simp [Matrix.mulVec, dotProduct, Traces.cInner, matRow]
      rw [h1]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (Traces.norm_cInner_le (fun j => star (matRow X i j)) v) 2
      rw [mul_pow, Traces.vecNorm_sq, Traces.vecNorm_sq] at h2
      have hst : Traces.vecNormSq (fun j => star (matRow X i j)) = Traces.vecNormSq (matRow X i) := by
        unfold Traces.vecNormSq; exact Finset.sum_congr rfl fun j _ => by simp
      rwa [hst] at h2
    have hv_le : β * Traces.vecNormSq v ≤ rowScore X P β α hM i := by
      linarith [Traces.vecNormSq_nonneg (X *ᵥ v), mul_nonneg hα (Traces.vecNormSq_nonneg (P *ᵥ v))]
    rw [le_div_iff₀ hβ]
    have hmul := mul_le_mul_of_nonneg_left hcs hβ.le
    rw [hnum] at hmul
    have h2 : β * (rowScore X P β α hM i) ^ 2 ≤ Traces.vecNormSq (matRow X i) * rowScore X P β α hM i := by
      calc β * (rowScore X P β α hM i) ^ 2 ≤ β * (Traces.vecNormSq (matRow X i) * Traces.vecNormSq v) := hmul
        _ = Traces.vecNormSq (matRow X i) * (β * Traces.vecNormSq v) := by ring
        _ ≤ Traces.vecNormSq (matRow X i) * rowScore X P β α hM i :=
            mul_le_mul_of_nonneg_left hv_le (Traces.vecNormSq_nonneg _)
    nlinarith only [h2, hm_pos]

/-- Cut-box Woodbury motion wrapper:
for any exterior prefix `T ⊆ D.extCoords` (`|T| ≤ t^{-(1+e_h)}`), energies `E, E'` inside an initial
dyadic cell `(lo0, hi0, rho0)`, and prestate `G` at `E` obeying `(P1)`, proves invertibility/symmetry
at `E'`, `OpNormLe G' (t^{5500} / rho0)`, and `OpNormLe (submat (G' - G) A₀ A₀) t^{5500}`. -/
theorem heat_cutBox_woodbury_motion {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (ht_ok : HeatExecClockOK D.c_D D.C_in D.C_met D.inp.A_bound D.inp.B0 D.inp.lam D.inp.t)
    (T_ext : Finset (Torus3D L)) (hT_sub : T_ext ⊆ D.extCoords)
    (hT_card : (T_ext.card : ℝ) ≤ D.inp.t ^ (-(1 + ehPar)))
    (hT_loc : ∀ x ∈ T_ext, ∃ b ∈ D.inp.B, (torusL1Dist L x b : ℝ) ≤ D.inp.t ^ (-4 : ℝ))
    (y : Torus3D L → ℂ) (hy_out : ∀ x, x ∉ T_ext → y x = D.inp.y0 x)
    (hy_bd : ∀ x ∈ T_ext, ‖y x‖ ≤ D.C_in) (hy_real : ∀ x ∈ T_ext, (y x).im = 0)
    {lo0 hi0 rho0 C_G0 E E' : ℝ}
    (hlo0 : D.E_lo ≤ lo0) (hhi0 : hi0 ≤ D.E_hi)
    (hρ_pos : 0 < rho0) (hρ_le1 : rho0 ≤ 1)
    (_hCG0_nn : 0 ≤ C_G0) (hρC0 : rho0 * C_G0 ≤ D.inp.t ^ (5900 : ℕ))
    (hG0_op : ∀ E₁ ∈ Set.Icc lo0 hi0, OpNormLe (cutSchrodingerMat L D.inp.Q D.inp.y0 E₁)⁻¹ C_G0)
    (hG0_osc : ∀ E₁ ∈ Set.Icc lo0 hi0, ∀ E₂ ∈ Set.Icc lo0 hi0,
      OpNormLe (submat ((cutSchrodingerMat L D.inp.Q D.inp.y0 E₂)⁻¹ - (cutSchrodingerMat L D.inp.Q D.inp.y0 E₁)⁻¹)
        (qFilter D.inp.Q D.inp.A0) (qFilter D.inp.Q D.inp.A0)) (D.inp.t ^ (5800 : ℕ)))
    (hE : E ∈ Set.Icc lo0 hi0) (hE' : E' ∈ Set.Icc lo0 hi0)
    (hP1 : ∀ i j : {w // w ∈ D.inp.Q}, i.1 ∈ heatNearSet D.inp → j.1 ∈ heatNearSet D.inp →
      (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * ‖(cutSchrodingerMat L D.inp.Q y E)⁻¹ i j‖ ≤ 2 * D.inp.A_bound) :
    let G := (cutSchrodingerMat L D.inp.Q y E)⁻¹
    let G' := (cutSchrodingerMat L D.inp.Q y E')⁻¹
    cutSchrodingerMat L D.inp.Q y E * G = 1 ∧ G * cutSchrodingerMat L D.inp.Q y E = 1 ∧ Gᵀ = G ∧
    cutSchrodingerMat L D.inp.Q y E' * G' = 1 ∧ G' * cutSchrodingerMat L D.inp.Q y E' = 1 ∧ G'ᵀ = G' ∧
    OpNormLe G' (D.inp.t ^ (5500 : ℕ) / rho0) ∧
    OpNormLe (submat (G' - G) (qFilter D.inp.Q D.inp.A0) (qFilter D.inp.Q D.inp.A0)) (D.inp.t ^ (5500 : ℕ)) := by
  intro G G'
  have ht0 := D.inp.ht_pos; have ht1 : D.inp.t ≤ 1 := ht_ok.1.1.trans (by norm_num)
  have hy_all_bd : ∀ x ∈ D.inp.Q, ‖y x‖ ≤ D.C_in := fun x hxQ => by
    by_cases hxT : x ∈ T_ext
    · exact hy_bd x hxT
    · rw [hy_out x hxT]; exact D.hy0_bd x hxQ
  have hreal_y : ∀ x ∈ D.inp.Q, x ∉ D.inp.A0 \ T_ext → (y x).im = 0 := fun x hxQ hxnot => by
    by_cases hxT : x ∈ T_ext
    · exact hy_real x hxT
    · rw [hy_out x hxT]; exact D.hreal_T0 x hxQ fun hxA => hxnot (Finset.mem_sdiff.mpr ⟨hxA, hxT⟩)
  have hdamp_y : ∀ x ∈ D.inp.A0 \ T_ext, D.c_D * D.inp.t ≤ -(y x).im := fun x hx => by
    rw [hy_out x (Finset.mem_sdiff.mp hx).2]; exact (D.hdamp_A0 x (Finset.mem_sdiff.mp hx).1).1
  have hE_Icc : E ∈ Set.Icc D.E_lo D.E_hi := ⟨hlo0.trans hE.1, hE.2.trans hhi0⟩
  have hE'_Icc : E' ∈ Set.Icc D.E_lo D.E_hi := ⟨hlo0.trans hE'.1, hE'.2.trans hhi0⟩
  have hap0E := cutBox_apriori_exp_bound D ht_ok.1 ∅ (Finset.empty_subset _) (by simp; positivity)
    (fun _ h => absurd h (Finset.notMem_empty _)) false D.inp.y0 D.hy0_bd
    (fun x hxQ hx => D.hreal_T0 x hxQ (by simpa using hx)) (fun x hx => (D.hdamp_A0 x (by simpa using hx)).1) hE_Icc
  have hap0E' := cutBox_apriori_exp_bound D ht_ok.1 ∅ (Finset.empty_subset _) (by simp; positivity)
    (fun _ h => absurd h (Finset.notMem_empty _)) false D.inp.y0 D.hy0_bd
    (fun x hxQ hx => D.hreal_T0 x hxQ (by simpa using hx)) (fun x hx => (D.hdamp_A0 x (by simpa using hx)).1) hE'_Icc
  have hapE := cutBox_apriori_exp_bound D ht_ok.1 T_ext hT_sub hT_card hT_loc false y hy_all_bd
    (fun x hxQ hx => hreal_y x hxQ (by simpa using hx)) (fun x hx => hdamp_y x (by simpa using hx)) hE_Icc
  have hapE' := cutBox_apriori_exp_bound D ht_ok.1 T_ext hT_sub hT_card hT_loc false y hy_all_bd
    (fun x hxQ hx => hreal_y x hxQ (by simpa using hx)) (fun x hx => hdamp_y x (by simpa using hx)) hE'_Icc
  let A₀ := qFilter D.inp.Q D.inp.A0
  let T_Q := qFilter D.inp.Q T_ext
  have hTA : T_Q ⊆ A₀ := fun w hw => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hT_sub (Finset.mem_filter.mp hw).2)).1).1⟩
  let vT : {w // w ∈ D.inp.Q} → ℂ := fun w => if w.1 ∈ T_ext then y w.1 - D.inp.y0 w.1 else 0
  have hv_supp : ∀ w ∉ T_Q, vT w = 0 := fun w hw => by
    have hn : w.1 ∉ T_ext := fun h => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [vT, hn]
  have hv_bd : ∀ w ∈ T_Q, ‖vT w‖ ≤ 2 * D.C_in := fun w hw => by
    have hT : w.1 ∈ T_ext := (Finset.mem_filter.mp hw).2
    simp only [vT, hT, ↓reduceIte]
    exact (norm_sub_le _ _).trans (by linarith [hy_bd w.1 hT, D.hy0_bd w.1 w.2])
  have hD_nn : ∀ w : {a // a ∈ D.inp.Q}, 0 ≤ cutBoxD D.inp.Q D.inp.y0 w := fun w => by
    unfold cutBoxD; by_cases hw : w.1 ∈ D.inp.A0
    · exact le_trans (mul_nonneg D.hcD_pos.le ht0.le) (D.hdamp_A0 w.1 hw).1
    · rw [D.hreal_T0 w.1 w.2 hw, neg_zero]
  have hD_supp : ∀ w ∉ A₀, cutBoxD D.inp.Q D.inp.y0 w = 0 := fun w hw => by
    unfold cutBoxD; rw [D.hreal_T0 w.1 w.2 (by simpa [A₀, qFilter] using hw), neg_zero]
  have hD_A : ∀ w ∈ A₀, D.c_D * D.inp.t ≤ cutBoxD D.inp.Q D.inp.y0 w := fun w hw =>
    (D.hdamp_A0 w.1 (Finset.mem_filter.mp hw).2).1
  have hmat_eq : ∀ E₁ : ℝ, shiftedDissipativeOp (cutBoxH0 D.inp.Q D.inp.y0) (cutBoxD D.inp.Q D.inp.y0) E₁ + Matrix.diagonal vT =
      cutSchrodingerMat L D.inp.Q y E₁ := fun E₁ => by
    rw [← cutSchrodingerMat_eq_shiftedDissipativeOp]
    ext u v; simp only [Matrix.add_apply, cutSchrodingerMat, Matrix.diagonal_apply, vT]
    by_cases huv : u = v
    · subst huv; simp only [↓reduceIte]; by_cases hu : u.1 ∈ T_ext
      · simp only [hu, ↓reduceIte]; ring
      · simp only [hu, ↓reduceIte, add_zero, hy_out u.1 hu]
    · simp [huv]
  have hKinv_E : OpNormLe (1 - submat G T_Q T_Q * Matrix.diagonal (fun i : {x // x ∈ T_Q} => vT i.1)) (D.inp.t ^ (-40 : ℝ)) := by
    have hsub_op : OpNormLe (submat G T_Q T_Q) ((T_Q.card : ℝ) * (2 * D.inp.A_bound)) := by
      have h1 := opNormLe_of_entry_le (submat G T_Q T_Q) (B := 2 * D.inp.A_bound) (by linarith [D.inp.hA_ge1]) fun i j => by
        have hiK : i.1.1 ∈ heatNearSet D.inp := (Finset.mem_sdiff.mp (hT_sub (Finset.mem_filter.mp i.2).2)).1
        have hjK : j.1.1 ∈ heatNearSet D.inp := (Finset.mem_sdiff.mp (hT_sub (Finset.mem_filter.mp j.2).2)).1
        have hp := hP1 i.1 j.1 hiK hjK
        have hw1 : (1 : ℝ) ≤ (1 + (torusL1Dist L i.1.1 j.1.1 : ℝ)) ^ betaPar :=
          Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (torusL1Dist L i.1.1 j.1.1)]) (by unfold betaPar; norm_num)
        dsimp only [submat, G]; nlinarith only [hp, hw1, norm_nonneg ((cutSchrodingerMat L D.inp.Q y E)⁻¹ i.1 j.1)]
      simpa [Fintype.card_coe, Real.sqrt_mul_self (Nat.cast_nonneg (α := ℝ) T_Q.card)] using h1
    have hV_op : OpNormLe (Matrix.diagonal (fun i : {x // x ∈ T_Q} => vT i.1)) (2 * D.C_in) :=
      opNormLe_diagonal _ (by linarith [D.hCin_ge1]) fun i => hv_bd i.1 i.2
    have hTQ_card : (T_Q.card : ℝ) ≤ D.inp.t ^ (-(1 + ehPar)) := by
      have hle : T_Q.card ≤ T_ext.card := Finset.card_le_card_of_injOn Subtype.val
        (fun w hw => (Finset.mem_filter.mp hw).2) (fun _ _ _ _ h => Subtype.ext h)
      exact (Nat.cast_le.mpr hle).trans hT_card
    have hprod := opNormLe_sub (opNormLe_one (n := {x // x ∈ T_Q})) (opNormLe_mul hsub_op hV_op)
    refine opNormLe_mono hprod ?_
    have hCin := D.hCin_ge1; have hA := D.inp.hA_ge1
    have h4AC_t : 4 * D.inp.A_bound * D.C_in * D.inp.t ≤ 1 := by
      have htd : D.inp.t ≤ 1 / (32 * D.C_in ^ 2 * (4 * D.inp.A_bound + D.C_in + 2)) := ht_ok.2.2.1.trans (min_le_right _ _)
      have h1' : D.inp.t * (32 * D.C_in ^ 2 * (4 * D.inp.A_bound + D.C_in + 2)) ≤ 1 :=
        (le_div_iff₀ (by positivity : 0 < 32 * D.C_in ^ 2 * (4 * D.inp.A_bound + D.C_in + 2))).mp htd
      have hA_C : 4 * D.inp.A_bound * D.C_in ≤ 32 * D.C_in ^ 2 * (4 * D.inp.A_bound + D.C_in + 2) := by
        have hC2 : D.C_in ≤ D.C_in ^ 2 := by nlinarith only [hCin]
        nlinarith only [hCin, hA, hC2]
      nlinarith only [h1', hA_C, ht0]
    have hmul_bd : (T_Q.card : ℝ) * (2 * D.inp.A_bound) * (2 * D.C_in) ≤ D.inp.t ^ (-(2 + ehPar)) := by
      have h4 : 4 * D.inp.A_bound * D.C_in ≤ D.inp.t ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, ← one_div, le_div_iff₀ ht0]; exact h4AC_t
      have hrw : (T_Q.card : ℝ) * (2 * D.inp.A_bound) * (2 * D.C_in) = (T_Q.card : ℝ) * (4 * D.inp.A_bound * D.C_in) := by ring
      rw [hrw]
      exact (mul_le_mul hTQ_card h4 (by positivity) (Real.rpow_nonneg ht0.le _)).trans_eq
        (by rw [← Real.rpow_add ht0]; congr 1; ring)
    have h2eh : D.inp.t ^ (-(2 + ehPar)) ≤ (1 / 2 : ℝ) * D.inp.t ^ (-40 : ℝ) := by
      have hrel : D.inp.t ^ (-(2 + ehPar)) = D.inp.t ^ (38 - ehPar) * D.inp.t ^ (-40 : ℝ) := by rw [← Real.rpow_add ht0]; congr 1; ring
      have h38 : D.inp.t ^ (38 - ehPar) ≤ 1 / 2 := (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ehPar; norm_num : (1 : ℝ) ≤ 38 - ehPar)).trans
        (by rw [Real.rpow_one]; exact ht_ok.1.1.trans (by norm_num))
      rw [hrel]; exact mul_le_mul_of_nonneg_right h38 (Real.rpow_nonneg ht0.le _)
    have h1_le : (1 : ℝ) ≤ (1 / 2 : ℝ) * D.inp.t ^ (-40 : ℝ) := by
      have h40 : D.inp.t ^ (40 : ℝ) ≤ 1 / 2 := (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num : (1 : ℝ) ≤ 40)).trans
        (by rw [Real.rpow_one]; exact ht_ok.1.1.trans (by norm_num))
      have hm := mul_le_mul_of_nonneg_right h40 (Real.rpow_nonneg ht0.le (-40 : ℝ))
      rw [← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero] at hm; linarith only [hm]
    linarith only [hmul_bd, h2eh, h1_le]
  have hwd := heat_woodbury_prefix_eq7 (cutBoxH0 D.inp.Q D.inp.y0) (cutBoxH0_transpose D.inp.Q D.inp.y0)
    (cutBoxD D.inp.Q D.inp.y0) hD_nn A₀ T_Q hTA hD_supp D.hcD_pos D.hCin_ge1 ht0 ht1 hρ_pos hρ_le1 hD_A E E'
    (cutSchrodingerMat L D.inp.Q D.inp.y0 E)⁻¹ (cutSchrodingerMat L D.inp.Q D.inp.y0 E')⁻¹ G G' vT hv_supp hv_bd
    (by rw [← cutSchrodingerMat_eq_shiftedDissipativeOp]; exact hap0E.1)
    (by rw [← cutSchrodingerMat_eq_shiftedDissipativeOp]; exact hap0E.2.1)
    (by rw [← cutSchrodingerMat_eq_shiftedDissipativeOp]; exact hap0E'.1)
    (by rw [← cutSchrodingerMat_eq_shiftedDissipativeOp]; exact hap0E'.2.1)
    (by rw [hmat_eq E]; exact hapE.1) (by rw [hmat_eq E]; exact hapE.2.1)
    (by rw [hmat_eq E']; exact hapE'.1) (by rw [hmat_eq E']; exact hapE'.2.1)
    (hG0_op E hE) (hG0_op E' hE') hρC0 (hG0_osc E hE E' hE') hKinv_E ht_ok.1.2.2.2.2.2.2.2.2.2
  exact ⟨hapE.1, hapE.2.1, hapE.2.2.1, hapE'.1, hapE'.2.1, hapE'.2.2.1, hwd.1, hwd.2⟩

/-- Checkpoint energy-shift score & potential perturbation bound:
across `|E' - E| ≤ rho0 * scheduleTau t j` at `β = 0, α = rho0 * scheduleTau t (j + 1)`,
every row score shifts by `≤ t^{2500}` and `scorePotential` shifts by `≤ t^{2400}`. -/
theorem heat_checkpoint_score_shift {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (ht_ok : HeatExecClockOK D.c_D D.C_in D.C_met D.inp.A_bound D.inp.B0 D.inp.lam D.inp.t)
    (T_ext : Finset (Torus3D L)) (hT_sub : T_ext ⊆ D.extCoords)
    (y : Torus3D L → ℂ) (E E' : ℝ) (G G' : Matrix {x // x ∈ D.inp.Q} {x // x ∈ D.inp.Q} ℂ)
    {rho0 : ℝ} (hρ_pos : 0 < rho0) (j : ℕ)
    (hw : |E' - E| ≤ rho0 * scheduleTau D.inp.t j)
    (hreal : ∀ x ∈ D.inp.Q, x ∉ D.inp.A0 \ T_ext → (y x).im = 0)
    (hdamp : ∀ x ∈ D.inp.A0 \ T_ext, D.c_D * D.inp.t ≤ -(y x).im)
    (hAG : cutSchrodingerMat L D.inp.Q y E * G = 1) (hGA : G * cutSchrodingerMat L D.inp.Q y E = 1)
    (hAG' : cutSchrodingerMat L D.inp.Q y E' * G' = 1) (hGA' : G' * cutSchrodingerMat L D.inp.Q y E' = 1)
    (hG'_op : OpNormLe G' (D.inp.t ^ (5500 : ℕ) / rho0)) :
    let α := rho0 * scheduleTau D.inp.t (j + 1)
    let R_Q := qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))
    let B_Q := qFilter D.inp.Q D.inp.B
    have hα_pos : 0 < α := by
      have hτ : 0 < scheduleTau D.inp.t (j + 1) := by
        rw [scheduleTau_eq_pow D.inp.t (j + 1) (by omega)]; exact pow_pos D.inp.ht_pos _
      exact mul_pos hρ_pos hτ
    have hBd : ∀ b ∈ D.inp.B, 0 < -(y b).im := fun b hb =>
      lt_of_lt_of_le (mul_pos D.hcD_pos D.inp.ht_pos)
        (hdamp b (Finset.mem_sdiff.mpr ⟨D.inp.hB_sub_A0 hb, fun hT => (Finset.mem_sdiff.mp (hT_sub hT)).2 hb⟩))
    let hM := regMat_posDef_cutBox D T_ext y E G hAG hBd le_rfl hα_pos
    let hM' := regMat_posDef_cutBox D T_ext y E' G' hAG' hBd le_rfl hα_pos
    Real.sqrt ((2 * |E' - E| * Real.sqrt (D.inp.t ^ (5500 : ℕ) / rho0) / Real.sqrt α) ^ 2 +
      (|E' - E| * (D.inp.t ^ (5500 : ℕ) / rho0)) ^ 2) ≤ (1 / 16 : ℝ) * D.inp.t ^ (1 + ePar) ∧
    (∀ i : {w // w ∈ R_Q},
      |rowScore (cutBoxX D.inp.Q y R_Q B_Q G') (weightedGreenCol (cutBoxD D.inp.Q y) B_Q G') 0 α hM' i -
       rowScore (cutBoxX D.inp.Q y R_Q B_Q G) (weightedGreenCol (cutBoxD D.inp.Q y) B_Q G) 0 α hM i| ≤
        D.inp.t ^ (2500 : ℕ)) ∧
    |scorePotential (cutBoxX D.inp.Q y R_Q B_Q G') (weightedGreenCol (cutBoxD D.inp.Q y) B_Q G') 0 α (D.inp.t ^ (1 + ePar)) hM' -
     scorePotential (cutBoxX D.inp.Q y R_Q B_Q G) (weightedGreenCol (cutBoxD D.inp.Q y) B_Q G) 0 α (D.inp.t ^ (1 + ePar)) hM| ≤
      D.inp.t ^ (2400 : ℕ) := by
  intro α R_Q B_Q hα_pos hBd hM hM'
  have ht0 := D.inp.ht_pos; have htq : D.inp.t ≤ 1 / 4 := ht_ok.1.1; have ht1 : D.inp.t ≤ 1 := htq.trans (by norm_num)
  have hτ_le1 : scheduleTau D.inp.t j ≤ 1 := by
    cases j with
    | zero => simp [scheduleTau]
    | succ k => rw [scheduleTau_eq_pow D.inp.t (k + 1) (by omega)]; exact pow_le_one₀ ht0.le ht1
  have hτ_pos1 : 0 < scheduleTau D.inp.t (j + 1) := by
    rw [scheduleTau_eq_pow D.inp.t (j + 1) (by omega)]; exact pow_pos ht0 _
  have hrat := (scheduleTau_bounds ht0 ht1).1 j
  have ht1_term : 2 * |E' - E| * Real.sqrt (D.inp.t ^ (5500 : ℕ) / rho0) / Real.sqrt α ≤ 2 * D.inp.t ^ (2718 : ℕ) := by
    have hsq5500 : Real.sqrt (D.inp.t ^ (5500 : ℕ) / rho0) = D.inp.t ^ (2750 : ℕ) / Real.sqrt rho0 := by
      rw [Real.sqrt_div (pow_nonneg ht0.le _), show D.inp.t ^ (5500 : ℕ) = (D.inp.t ^ (2750 : ℕ)) ^ 2 by ring,
        Real.sqrt_sq (pow_nonneg ht0.le _)]
    have hsqα : Real.sqrt α = Real.sqrt rho0 * Real.sqrt (scheduleTau D.inp.t (j + 1)) := Real.sqrt_mul hρ_pos.le _
    rw [hsq5500, hsqα]
    have hsqρ_ne : Real.sqrt rho0 ≠ 0 := (Real.sqrt_pos.mpr hρ_pos).ne'
    have hsqτ_ne : Real.sqrt (scheduleTau D.inp.t (j + 1)) ≠ 0 := (Real.sqrt_pos.mpr hτ_pos1).ne'
    have h1 : 2 * |E' - E| * (D.inp.t ^ (2750 : ℕ) / Real.sqrt rho0) / (Real.sqrt rho0 * Real.sqrt (scheduleTau D.inp.t (j + 1))) ≤
        2 * (rho0 * scheduleTau D.inp.t j) * (D.inp.t ^ (2750 : ℕ) / Real.sqrt rho0) / (Real.sqrt rho0 * Real.sqrt (scheduleTau D.inp.t (j + 1))) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw zero_le_two) (by positivity)) (by positivity)
    have h2 : 2 * (rho0 * scheduleTau D.inp.t j) * (D.inp.t ^ (2750 : ℕ) / Real.sqrt rho0) / (Real.sqrt rho0 * Real.sqrt (scheduleTau D.inp.t (j + 1))) =
        2 * (scheduleTau D.inp.t j / Real.sqrt (scheduleTau D.inp.t (j + 1))) * D.inp.t ^ (2750 : ℕ) := by
      have hsq : Real.sqrt rho0 * Real.sqrt rho0 = rho0 := Real.mul_self_sqrt hρ_pos.le
      field_simp [hsqρ_ne, hsqτ_ne]; rw [show Real.sqrt rho0 ^ 2 = rho0 by rw [sq, hsq]]; ring
    rw [h2] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat zero_le_two) (pow_nonneg ht0.le _)).trans_eq ?_)
    have hpow : D.inp.t ^ (2750 : ℕ) = D.inp.t ^ (32 : ℕ) * D.inp.t ^ (2718 : ℕ) := by rw [← pow_add]
    rw [hpow]; field_simp [(pow_pos ht0 32).ne']
  have ht2_term : |E' - E| * (D.inp.t ^ (5500 : ℕ) / rho0) ≤ D.inp.t ^ (2718 : ℕ) := by
    have h1 := mul_le_mul_of_nonneg_right hw (div_nonneg (pow_nonneg ht0.le 5500) hρ_pos.le)
    have h2 : rho0 * scheduleTau D.inp.t j * (D.inp.t ^ (5500 : ℕ) / rho0) = scheduleTau D.inp.t j * D.inp.t ^ (5500 : ℕ) := by
      field_simp [hρ_pos.ne']
    rw [h2] at h1
    exact h1.trans ((mul_le_of_le_one_left (pow_nonneg ht0.le _) hτ_le1).trans (pow_le_pow_of_le_one ht0.le ht1 (by omega)))
  have hη_bd : Real.sqrt ((2 * |E' - E| * Real.sqrt (D.inp.t ^ (5500 : ℕ) / rho0) / Real.sqrt α) ^ 2 +
      (|E' - E| * (D.inp.t ^ (5500 : ℕ) / rho0)) ^ 2) ≤ D.inp.t ^ (2600 : ℕ) := by
    have hsq : (2 * |E' - E| * Real.sqrt (D.inp.t ^ (5500 : ℕ) / rho0) / Real.sqrt α) ^ 2 +
        (|E' - E| * (D.inp.t ^ (5500 : ℕ) / rho0)) ^ 2 ≤ (3 * D.inp.t ^ (2718 : ℕ)) ^ 2 := by
      have ha := pow_le_pow_left₀ (by positivity) ht1_term 2
      have hb := pow_le_pow_left₀ (by positivity) ht2_term 2
      nlinarith only [ha, hb, pow_nonneg ht0.le 2718]
    refine (Real.sqrt_le_sqrt hsq).trans ?_
    rw [Real.sqrt_sq (by positivity)]
    have h118 : 3 * D.inp.t ^ (118 : ℕ) ≤ 1 := by
      have h1 : D.inp.t ^ (118 : ℕ) ≤ 1 / 4 := (pow_le_pow_of_le_one ht0.le ht1 (by omega : 1 ≤ 118)).trans (by simpa using htq)
      linarith only [h1]
    have hpow : D.inp.t ^ (2718 : ℕ) = D.inp.t ^ (118 : ℕ) * D.inp.t ^ (2600 : ℕ) := by rw [← pow_add]
    rw [hpow, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right h118 (pow_nonneg ht0.le _)).trans_eq (one_mul _)
  have h2600_l : D.inp.t ^ (2600 : ℕ) ≤ (1 / 16 : ℝ) * D.inp.t ^ (1 + ePar) := by
    have h1 : D.inp.t ^ (2600 : ℕ) = D.inp.t ^ (2598 : ℕ) * D.inp.t ^ (2 : ℕ) := by rw [← pow_add]
    have h2 : D.inp.t ^ (2598 : ℕ) ≤ 1 / 16 := by
      have h3 : D.inp.t ^ (2598 : ℕ) ≤ D.inp.t ^ (2 : ℕ) := pow_le_pow_of_le_one ht0.le ht1 (by omega)
      nlinarith only [h3, htq, ht0]
    have h3 : D.inp.t ^ (2 : ℕ) ≤ D.inp.t ^ (1 + ePar) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ePar; norm_num)
    rw [h1]; exact mul_le_mul h2 h3 (pow_nonneg ht0.le _) (by norm_num)
  have hrow_diff : ∀ i : {w // w ∈ R_Q},
      |rowScore (cutBoxX D.inp.Q y R_Q B_Q G') (weightedGreenCol (cutBoxD D.inp.Q y) B_Q G') 0 α hM' i -
       rowScore (cutBoxX D.inp.Q y R_Q B_Q G) (weightedGreenCol (cutBoxD D.inp.Q y) B_Q G) 0 α hM i| ≤ D.inp.t ^ (2500 : ℕ) := fun i => by
    let A_Q := qFilter D.inp.Q (D.inp.A0 \ T_ext)
    have hD_nn : ∀ x : {a // a ∈ D.inp.Q}, 0 ≤ cutBoxD D.inp.Q y x := fun x => by
      unfold cutBoxD; by_cases hx : x.1 ∈ D.inp.A0 \ T_ext
      · exact le_trans (mul_nonneg D.hcD_pos.le ht0.le) (hdamp x.1 hx)
      · rw [hreal x.1 x.2 hx, neg_zero]
    have hD_supp : ∀ x ∉ A_Q, cutBoxD D.inp.Q y x = 0 := fun x hx => by
      unfold cutBoxD; rw [hreal x.1 x.2 (by simpa [A_Q, qFilter] using hx), neg_zero]
    have hBA_Q : B_Q ⊆ A_Q := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr
      ⟨D.inp.hB_sub_A0 (Finset.mem_filter.mp hx).2, fun hT => (Finset.mem_sdiff.mp (hT_sub hT)).2 (Finset.mem_filter.mp hx).2⟩⟩
    have hRA_Q : R_Q ⊆ A_Q := fun x hx => by
      simp only [A_Q, R_Q, qFilter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_union] at hx ⊢
      exact ⟨hx.1, fun h => hx.2 (Or.inr h)⟩
    have hBR_disj : Disjoint B_Q R_Q := Finset.disjoint_left.mpr fun x hxB hxR =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxR).2).2 (Finset.mem_union_left _ (Finset.mem_filter.mp hxB).2)
    have hEeq : E + (E' - E) = E' := by ring
    have h2600_half : D.inp.t ^ (2600 : ℕ) ≤ 1 / 2 := (pow_le_pow_of_le_one ht0.le ht1 (by omega : 1 ≤ 2600)).trans (by simpa using htq.trans (by norm_num))
    rw [cutSchrodingerMat_eq_shiftedDissipativeOp] at hAG hGA hAG' hGA'
    have hsh := heat_energy_shift_score_bound (cutBoxH0 D.inp.Q y) (cutBoxH0_transpose D.inp.Q y)
      (cutBoxD D.inp.Q y) hD_nn A_Q B_Q R_Q hD_supp hBA_Q hRA_Q hBR_disj E (E' - E) G G'
      (div_nonneg (pow_nonneg ht0.le _) hρ_pos.le) le_rfl hα_pos (pow_nonneg ht0.le _) h2600_half
      hAG hGA (hEeq.symm ▸ hAG') (hEeq.symm ▸ hGA') hG'_op hM hM' hη_bd i
    refine hsh.trans ?_
    have h8 : 8 * D.inp.t ^ (100 : ℕ) ≤ 1 := by
      have h1 : D.inp.t ^ (100 : ℕ) ≤ D.inp.t ^ (2 : ℕ) := pow_le_pow_of_le_one ht0.le ht1 (by omega)
      nlinarith only [h1, htq, ht0]
    have hpow : D.inp.t ^ (2600 : ℕ) = D.inp.t ^ (100 : ℕ) * D.inp.t ^ (2500 : ℕ) := by rw [← pow_add]
    rw [hpow, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right h8 (pow_nonneg ht0.le _)).trans_eq (one_mul _)
  refine ⟨hη_bd.trans h2600_l, hrow_diff, ?_⟩
  unfold scorePotential scoreSqSum totalScore
  have hl1 : D.inp.t ^ (1 + ePar) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by unfold ePar; norm_num)
  have hpt : ∀ i : {w // w ∈ R_Q},
      |((rowScore (cutBoxX D.inp.Q y R_Q B_Q G') (weightedGreenCol (cutBoxD D.inp.Q y) B_Q G') 0 α hM' i) ^ 2 -
        (rowScore (cutBoxX D.inp.Q y R_Q B_Q G) (weightedGreenCol (cutBoxD D.inp.Q y) B_Q G) 0 α hM i) ^ 2) -
       10 * D.inp.t ^ (1 + ePar) *
        (rowScore (cutBoxX D.inp.Q y R_Q B_Q G') (weightedGreenCol (cutBoxD D.inp.Q y) B_Q G') 0 α hM' i -
         rowScore (cutBoxX D.inp.Q y R_Q B_Q G) (weightedGreenCol (cutBoxD D.inp.Q y) B_Q G) 0 α hM i)| ≤ 12 * D.inp.t ^ (2500 : ℕ) := fun i => by
    set m1 := rowScore (cutBoxX D.inp.Q y R_Q B_Q G') (weightedGreenCol (cutBoxD D.inp.Q y) B_Q G') 0 α hM' i
    set m0 := rowScore (cutBoxX D.inp.Q y R_Q B_Q G) (weightedGreenCol (cutBoxD D.inp.Q y) B_Q G) 0 α hM i
    have hm1 := rowScore_basic_bounds (cutBoxX D.inp.Q y R_Q B_Q G') (weightedGreenCol (cutBoxD D.inp.Q y) B_Q G') le_rfl hα_pos.le hM'
    have hm0 := rowScore_basic_bounds (cutBoxX D.inp.Q y R_Q B_Q G) (weightedGreenCol (cutBoxD D.inp.Q y) B_Q G) le_rfl hα_pos.le hM
    have hfac : (m1 ^ 2 - m0 ^ 2) - 10 * D.inp.t ^ (1 + ePar) * (m1 - m0) = (m1 + m0 - 10 * D.inp.t ^ (1 + ePar)) * (m1 - m0) := by ring
    rw [hfac, abs_mul]
    have hcoef : |m1 + m0 - 10 * D.inp.t ^ (1 + ePar)| ≤ 12 := by
      rw [abs_le]; constructor <;> linarith [hm1.1 i, hm1.2.1 i, hm0.1 i, hm0.2.1 i, hl1, Real.rpow_pos_of_pos ht0 (1 + ePar)]
    exact mul_le_mul hcoef (hrow_diff i) (abs_nonneg _) (by norm_num)
  have hsum_eq : (∑ i : {w // w ∈ R_Q}, (rowScore _ _ 0 α hM' i) ^ 2 - 10 * D.inp.t ^ (1 + ePar) * ∑ i : {w // w ∈ R_Q}, rowScore _ _ 0 α hM' i) -
      (∑ i : {w // w ∈ R_Q}, (rowScore _ _ 0 α hM i) ^ 2 - 10 * D.inp.t ^ (1 + ePar) * ∑ i : {w // w ∈ R_Q}, rowScore _ _ 0 α hM i) =
      ∑ i : {w // w ∈ R_Q}, (((rowScore _ _ 0 α hM' i) ^ 2 - (rowScore _ _ 0 α hM i) ^ 2) -
        10 * D.inp.t ^ (1 + ePar) * (rowScore _ _ 0 α hM' i - rowScore _ _ 0 α hM i)) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [hsum_eq]
  have hle : |∑ i : {w // w ∈ R_Q}, (((rowScore _ _ 0 α hM' i) ^ 2 - (rowScore _ _ 0 α hM i) ^ 2) -
      10 * D.inp.t ^ (1 + ePar) * (rowScore _ _ 0 α hM' i - rowScore _ _ 0 α hM i))| ≤ (R_Q.card : ℝ) * (12 * D.inp.t ^ (2500 : ℕ)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hpt i).trans_eq (by simp))
  have hR_le : (R_Q.card : ℝ) ≤ D.inp.t ^ (-30 : ℝ) :=
    (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq (by simp))).trans D.inp.hQ_card
  refine hle.trans ((mul_le_mul_of_nonneg_right hR_le (by positivity)).trans ?_)
  have hrew : D.inp.t ^ (-30 : ℝ) * (12 * D.inp.t ^ (2500 : ℕ)) = (12 * D.inp.t ^ (70 : ℕ)) * D.inp.t ^ (2400 : ℕ) := by
    rw [show D.inp.t ^ (2500 : ℕ) = D.inp.t ^ (2500 : ℝ) by rw [← Real.rpow_natCast]; norm_num,
      show D.inp.t ^ (70 : ℕ) = D.inp.t ^ (70 : ℝ) by rw [← Real.rpow_natCast]; norm_num,
      show D.inp.t ^ (2400 : ℕ) = D.inp.t ^ (2400 : ℝ) by rw [← Real.rpow_natCast]; norm_num]
    calc D.inp.t ^ (-30 : ℝ) * (12 * D.inp.t ^ (2500 : ℝ)) = 12 * (D.inp.t ^ (-30 : ℝ) * D.inp.t ^ (2500 : ℝ)) := by ring
      _ = 12 * (D.inp.t ^ (70 : ℝ) * D.inp.t ^ (2400 : ℝ)) := by rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 2; norm_num
      _ = _ := by ring
  have h12 : 12 * D.inp.t ^ (70 : ℕ) ≤ 1 := by
    have h1 : D.inp.t ^ (70 : ℕ) ≤ D.inp.t ^ (2 : ℕ) := pow_le_pow_of_le_one ht0.le ht1 (by omega)
    nlinarith only [h1, htq, ht0]
  rw [hrew]; exact (mul_le_mul_of_nonneg_right h12 (pow_nonneg ht0.le _)).trans_eq (one_mul _)

/-- Antitonicity step `scheduleTau t (j + 1) ≤ scheduleTau t j` for `0 < t ≤ 1`. -/
lemma scheduleTau_succ_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (j : ℕ) :
    scheduleTau t (j + 1) ≤ scheduleTau t j := by
  cases j with
  | zero =>
    rw [scheduleTau_eq_pow t 1 (by omega)]; simp only [scheduleTau]
    exact pow_le_one₀ ht0.le ht1
  | succ k =>
    rw [scheduleTau_eq_pow t (k + 2) (by omega), scheduleTau_eq_pow t (k + 1) (by omega)]
    exact pow_le_pow_of_le_one ht0.le ht1 (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Uniform `t^{10^{-26}} ≤ 10^{-7}` helper from `HeatExecClockOK`. -/
lemma he3_t_tiny_le {c_D C_in C_met A_bound lam t : ℝ} {B0 : ℕ}
    (hcD : 0 < c_D) (hCin : 1 ≤ C_in) (hA : 1 ≤ A_bound) (ht0 : 0 < t)
    (ht_ok : HeatExecClockOK c_D C_in C_met A_bound B0 lam t) :
    t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 / (10 : ℝ) ^ 7 := by
  have htiny := ht_ok.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hCpt, hC1, hC2, _, _, hCw, hCj, _, _, _, _, _, hCsj, _, hClin⟩ := heConsts_pos hcD hCin hA
  set S := heCj c_D C_in A_bound + heCsj c_D C_in A_bound + heClin c_D C_in A_bound +
    heC1 C_in + heC2 C_in + heCpt C_in + heCw c_D A_bound + 16 * A_bound ^ 2 + C_in / c_D + 1
  have hA2 : (1 : ℝ) ≤ A_bound ^ 2 := by nlinarith only [hA]
  have hdiv : 0 < C_in / c_D := div_pos (by linarith only [hCin]) hcD
  have hS17 : (17 : ℝ) ≤ S := by dsimp only [S]; linarith only [hCpt, hC1, hC2, hCw, hCj, hCsj, hClin, hA2, hdiv]
  have hB4 : (4 : ℝ) ≤ ((2 * B0 + 4 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 2 * B0 + 4 by omega)
  have hS4 : (17 : ℝ) ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) hS17 4
  have hprod : 4 * (17 : ℝ) ^ 4 ≤ ((2 * B0 + 4 : ℕ) : ℝ) * S ^ 4 := mul_le_mul hB4 hS4 (by positivity) (by positivity)
  have h1 := (mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg ht0.le _)).trans htiny
  linarith only [h1]

/-- Hop-depth distance cap: `((B0 + 1) : ℝ) * ⌈t^{-u}⌉ ≤ 10 * t^{-χ}` and `≤ (1/2) * t^{-4}`. -/
lemma he3_hop_dist_le {c_D C_in C_met A_bound lam t : ℝ} {B0 : ℕ}
    (hcD : 0 < c_D) (hCin : 1 ≤ C_in) (hA : 1 ≤ A_bound) (ht0 : 0 < t)
    (ht_ok : HeatExecClockOK c_D C_in C_met A_bound B0 lam t) :
    ((B0 + 1 : ℕ) : ℝ) * (Nat.ceil (t ^ (-uPar)) : ℝ) ≤ 10 * t ^ (-chiPar) ∧
    ((B0 + 1 : ℕ) : ℝ) * (Nat.ceil (t ^ (-uPar)) : ℝ) ≤ (1 / 2 : ℝ) * t ^ (-4 : ℝ) := by
  have ht1 : t ≤ 1 := ht_ok.1.1.trans (by norm_num)
  have htiny := ht_ok.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hCpt, hC1, hC2, _, _, hCw, hCj, _, _, _, _, _, hCsj, _, hClin⟩ := heConsts_pos hcD hCin hA
  set S := heCj c_D C_in A_bound + heCsj c_D C_in A_bound + heClin c_D C_in A_bound +
    heC1 C_in + heC2 C_in + heCpt C_in + heCw c_D A_bound + 16 * A_bound ^ 2 + C_in / c_D + 1
  have hS1 : (1 : ℝ) ≤ S ^ 4 := one_le_pow₀ (by dsimp only [S]; linarith only [hCpt, hC1, hC2, hCw, hCj, hCsj, hClin, sq_nonneg A_bound, div_pos (by linarith only [hCin] : 0 < C_in) hcD])
  have hB_t : ((B0 + 1 : ℕ) : ℝ) * t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 / 64 := by
    have hB_le : ((B0 + 1 : ℕ) : ℝ) ≤ ((2 * B0 + 4 : ℕ) : ℝ) := by exact_mod_cast (show B0 + 1 ≤ 2 * B0 + 4 by omega)
    exact (mul_le_mul_of_nonneg_right (hB_le.trans (le_mul_of_one_le_right (by positivity) hS1)) (Real.rpow_nonneg ht0.le _)).trans htiny
  have h1u : (1 : ℝ) ≤ t ^ (-uPar) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by unfold uPar; norm_num)
  have hceil : (Nat.ceil (t ^ (-uPar)) : ℝ) ≤ 2 * t ^ (-uPar) := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ t ^ (-uPar) by positivity)).le; linarith only [this, h1u]
  have hmain : ∀ {γ : ℝ}, (1 / (10 : ℝ) ^ 26 : ℝ) ≤ γ - uPar →
      ((B0 + 1 : ℕ) : ℝ) * (Nat.ceil (t ^ (-uPar)) : ℝ) ≤ (1 / 32 : ℝ) * t ^ (-γ) := fun {γ} hγ => by
    have hpow : t ^ (γ - uPar) ≤ t ^ (1 / (10 : ℝ) ^ 26) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hγ
    have hrel : t ^ (-uPar) = t ^ (γ - uPar) * t ^ (-γ) := by rw [← Real.rpow_add ht0]; congr 1; ring
    calc ((B0 + 1 : ℕ) : ℝ) * (Nat.ceil (t ^ (-uPar)) : ℝ)
        ≤ ((B0 + 1 : ℕ) : ℝ) * (2 * t ^ (-uPar)) := mul_le_mul_of_nonneg_left hceil (by positivity)
      _ = 2 * (((B0 + 1 : ℕ) : ℝ) * t ^ (γ - uPar)) * t ^ (-γ) := by rw [hrel]; ring
      _ ≤ 2 * (1 / 64) * t ^ (-γ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans hB_t) zero_le_two) (Real.rpow_nonneg ht0.le _)
      _ = (1 / 32 : ℝ) * t ^ (-γ) := by ring
  exact ⟨(hmain (by unfold chiPar uPar; norm_num)).trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg ht0.le _)),
    (hmain (by unfold uPar; norm_num)).trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg ht0.le _))⟩

/-- Pole-avoidance child subdivision reserving slot `0` for the exit region (`children 0 = none`). -/
theorem exists_childSubdiv_with_exit {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (ht_ok : HeatAprioriClockOK D.c_D D.C_in D.C_met D.inp.t)
    (T_ext : Finset (Torus3D L)) (hT_sub : T_ext ⊆ D.extCoords)
    (hT_card : (T_ext.card : ℝ) ≤ D.inp.t ^ (-(1 + ehPar)))
    (hT_loc : ∀ x ∈ T_ext, ∃ b ∈ D.inp.B, (torusL1Dist L x b : ℝ) ≤ D.inp.t ^ (-4 : ℝ))
    (y_sharp : Torus3D L → ℂ)
    (hy_bd : ∀ x ∈ D.inp.Q, ‖y_sharp x‖ ≤ D.C_in)
    (hreal : ∀ x ∈ D.inp.Q, x ∉ D.inp.A0 \ (D.inp.B ∪ T_ext) → (y_sharp x).im = 0)
    (hdamp : ∀ x ∈ D.inp.A0 \ (D.inp.B ∪ T_ext), D.c_D * D.inp.t ≤ -(y_sharp x).im)
    {a b α : ℝ} (ha : D.E_lo ≤ a) (hab : a ≤ b) (hb : b ≤ D.E_hi) (hα : 0 < α) :
    let M_child : ℕ := Nat.ceil (4 * D.inp.t ^ (-80 : ℝ)) + 1
    ∃ children : Fin M_child → Option (ℝ × ℝ),
      children ⟨0, Nat.succ_pos _⟩ = none ∧
      (∀ idx p, children idx = some p → a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b ∧ p.2 - p.1 ≤ α) ∧
      (∀ E ∈ Set.Icc a b, (∀ idx p, children idx = some p → E ∉ Set.Icc p.1 p.2) →
        OpNormLe (cutSchrodingerMat L D.inp.Q y_sharp E)⁻¹ α⁻¹) := by
  classical
  intro M_child; have ht0 := D.inp.ht_pos; have ht1 : D.inp.t ≤ 1 := ht_ok.1.trans (by norm_num)
  let R := D.inp.A0 \ (D.inp.B ∪ T_ext)
  have hD_nn : ∀ x : {w // w ∈ D.inp.Q}, 0 ≤ cutBoxD D.inp.Q y_sharp x := fun x => by
    unfold cutBoxD; by_cases hx : x.1 ∈ R
    · exact le_trans (mul_nonneg D.hcD_pos.le ht0.le) (hdamp x.1 hx)
    · rw [hreal x.1 x.2 hx, neg_zero]
  have hD_supp : ∀ x : {w // w ∈ D.inp.Q}, x ∉ qFilter D.inp.Q R → cutBoxD D.inp.Q y_sharp x = 0 := fun x hx => by
    have hnr : x.1 ∉ R := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    unfold cutBoxD; rw [hreal x.1 x.2 hnr, neg_zero]
  obtain ⟨μs, _, hμs_hi⟩ := dissipative_spectral_resolvent_bound (cutBoxH0 D.inp.Q y_sharp)
    (cutBoxH0_transpose D.inp.Q y_sharp) (cutBoxD D.inp.Q y_sharp) hD_nn (qFilter D.inp.Q R) hD_supp
  obtain ⟨S, hS_card, hS_mem, hS_out⟩ := pole_avoidance_child_subdivision a b α D.inp.t hab hα ht0 μs
  have hcard_le : S.card ≤ M_child - 1 := by
    have h1ge : (1 : ℝ) ≤ D.inp.t ^ (-50 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
    have hQcard : (Fintype.card {x // x ∈ D.inp.Q} : ℝ) ≤ D.inp.t ^ (-30 : ℝ) := by simpa [Fintype.card_coe] using D.inp.hQ_card
    have hSr : (S.card : ℝ) ≤ 4 * D.inp.t ^ (-80 : ℝ) := by
      have h1 : (S.card : ℝ) ≤ D.inp.t ^ (-30 : ℝ) * (4 * D.inp.t ^ (-50 : ℝ)) :=
        hS_card.trans (mul_le_mul hQcard (by linarith) (by positivity) (by positivity))
      refine h1.trans_eq ?_; rw [mul_left_comm, ← Real.rpow_add ht0]; congr 2; norm_num
    have hceil : 4 * D.inp.t ^ (-80 : ℝ) ≤ ((M_child - 1 : ℕ) : ℝ) := by
      have : M_child - 1 = Nat.ceil (4 * D.inp.t ^ (-80 : ℝ)) := by simp [M_child]
      rw [this]; exact Nat.le_ceil _
    exact_mod_cast hSr.trans hceil
  let e := S.equivFin
  let children : Fin M_child → Option (ℝ × ℝ) := fun idx =>
    if h : 0 < idx.val ∧ idx.val - 1 < S.card then some (e.symm ⟨idx.val - 1, h.2⟩).1 else none
  refine ⟨children, by simp [children], fun idx p hp => ?_, fun E hE hout => ?_⟩
  · dsimp only [children] at hp; split_ifs at hp with hlt
    simp only [Option.some.injEq] at hp; subst hp; exact hS_mem _ (e.symm ⟨idx.val - 1, hlt.2⟩).2
  · have houtS : ∀ p ∈ S, E ∉ Set.Icc p.1 p.2 := fun p hpS => by
      let k := e ⟨p, hpS⟩
      have hk1 : k.val + 1 < M_child := by have := k.isLt; omega
      have hck : children ⟨k.val + 1, hk1⟩ = some p := by
        dsimp only [children]; rw [dite_eq_left ⟨Nat.succ_pos _, by simp [k.isLt]⟩]
        have hsym : e.symm ⟨k.val, k.isLt⟩ = ⟨p, hpS⟩ := by simp [k]
        simp [hsym]
      exact hout ⟨k.val + 1, hk1⟩ p hck
    have hdist := hS_out E hE houtS
    have hap := cutBox_apriori_exp_bound D ht_ok T_ext hT_sub hT_card hT_loc true y_sharp hy_bd hreal hdamp ⟨ha.trans hE.1, hE.2.trans hb⟩
    have hR := hap.1; have hL := hap.2.1; rw [cutSchrodingerMat_eq_shiftedDissipativeOp] at hR hL
    have hsp := (hμs_hi E (D.inp.t ^ (-50 : ℝ) * α) _ (by positivity) hdist hR hL).2
    have h20r : D.inp.t ^ (20 : ℕ) = D.inp.t ^ (20 : ℝ) := (Real.rpow_natCast D.inp.t 20).symm
    have hbd : 2 * (Fintype.card {x // x ∈ D.inp.Q} : ℝ) / (D.inp.t ^ (-50 : ℝ) * α) ≤ α⁻¹ := by
      rw [Fintype.card_coe, div_eq_mul_inv, mul_inv, ← mul_assoc]
      have hcoef : 2 * (D.inp.Q.card : ℝ) * (D.inp.t ^ (-50 : ℝ))⁻¹ ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left D.inp.hQ_card zero_le_two)
          (inv_nonneg.mpr (Real.rpow_nonneg ht0.le (-50 : ℝ)))
        have h2 : 2 * D.inp.t ^ (-30 : ℝ) * (D.inp.t ^ (-50 : ℝ))⁻¹ = 2 * D.inp.t ^ (20 : ℕ) := by
          rw [← Real.rpow_neg ht0.le, neg_neg, mul_assoc, ← Real.rpow_add ht0, h20r]; congr 2; norm_num
        rw [h2] at h1; exact h1.trans ht_ok.2.2.2.2.2.2.2.2.1
      simpa using mul_le_mul_of_nonneg_right hcoef (inv_nonneg.mpr hα.le)
    rw [cutSchrodingerMat_eq_shiftedDissipativeOp]; exact opNormLe_mono hsp hbd

/-- Elementary scattering bound: every row of `cutBoxX` has `‖matRow X i‖₂² ≤ 4`. -/
lemma cutBoxX_rowNormSq_le_four {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (T_ext : Finset (Torus3D L)) (hT_sub : T_ext ⊆ D.extCoords)
    (y : Torus3D L → ℂ) (E : ℝ) (G : Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ)
    (hreal : ∀ w ∈ D.inp.Q, w ∉ D.inp.A0 \ T_ext → (y w).im = 0)
    (hdamp : ∀ w ∈ D.inp.A0 \ T_ext, D.c_D * D.inp.t ≤ -(y w).im)
    (hAG : cutSchrodingerMat L D.inp.Q y E * G = 1) (hGA : G * cutSchrodingerMat L D.inp.Q y E = 1)
    (i : {w // w ∈ qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))}) :
    Traces.vecNormSq (matRow (cutBoxX D.inp.Q y (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext)))
      (qFilter D.inp.Q D.inp.B) G) i) ≤ 4 := by
  let A_Q := qFilter D.inp.Q (D.inp.A0 \ T_ext)
  let R_Q := qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))
  let B_Q := qFilter D.inp.Q D.inp.B
  have hD_nn : ∀ w : {a // a ∈ D.inp.Q}, 0 ≤ cutBoxD D.inp.Q y w := fun w => by
    unfold cutBoxD; by_cases hw : w.1 ∈ D.inp.A0 \ T_ext
    · exact le_trans (mul_nonneg D.hcD_pos.le D.inp.ht_pos.le) (hdamp w.1 hw)
    · rw [hreal w.1 w.2 hw, neg_zero]
  have hD_supp : ∀ w ∉ A_Q, cutBoxD D.inp.Q y w = 0 := fun w hw => by
    unfold cutBoxD; rw [hreal w.1 w.2 (by simpa [A_Q, qFilter] using hw), neg_zero]
  rw [cutSchrodingerMat_eq_shiftedDissipativeOp] at hAG hGA
  have hS1 := (scattering_eq5_package (cutBoxH0 D.inp.Q y) (cutBoxH0_transpose D.inp.Q y)
    (cutBoxD D.inp.Q y) hD_nn A_Q hD_supp E G hAG hGA).2.1
  have hS : OpNormLe (scatteringMat (cutBoxD D.inp.Q y) A_Q G) 1 := ⟨zero_le_one, fun v => by
    rw [one_mul, Traces.vecNorm, Traces.vecNorm]
    refine le_of_eq (congrArg Real.sqrt ?_)
    have hstar : star (scatteringMat (cutBoxD D.inp.Q y) A_Q G *ᵥ v) =
        star v ᵥ* (scatteringMat (cutBoxD D.inp.Q y) A_Q G)ᴴ := by
      ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    have h1 : star (scatteringMat (cutBoxD D.inp.Q y) A_Q G *ᵥ v) ⬝ᵥ (scatteringMat (cutBoxD D.inp.Q y) A_Q G *ᵥ v) =
        star v ⬝ᵥ v := by
      rw [hstar, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hS1, Matrix.vecMul_one]
    have hre := congrArg Complex.re h1
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    exact hre⟩
  have hS_sub : OpNormLe (scatteringMat (cutBoxD D.inp.Q y) A_Q G - 1) 2 :=
    opNormLe_mono (opNormLe_sub hS (opNormLe_one (n := {w // w ∈ A_Q}))) (by norm_num)
  have hS_T : OpNormLe (scatteringMat (cutBoxD D.inp.Q y) A_Q G - 1)ᴴ 2 := opNormLe_conjTranspose hS_sub
  have hiA : i.1 ∈ A_Q := by
    have h1 := (Finset.mem_filter.mp i.2).2
    simp only [A_Q, qFilter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_union] at h1 ⊢
    exact ⟨h1.1, fun h => h1.2 (Or.inr h)⟩
  let e_i : {w // w ∈ A_Q} → ℂ := fun w => if w = ⟨i.1, hiA⟩ then 1 else 0
  have he_n : Traces.vecNormSq e_i = 1 := by
    unfold Traces.vecNormSq
    rw [Finset.sum_eq_single ⟨i.1, hiA⟩ (fun w _ hne => by simp [e_i, hne]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [e_i]
  have hrow_sq : Traces.vecNormSq ((scatteringMat (cutBoxD D.inp.Q y) A_Q G - 1)ᴴ *ᵥ e_i) ≤ 4 := by
    have h1 := hS_T.2 e_i
    have h2 := pow_le_pow_left₀ (Traces.vecNorm_nonneg _) h1 2
    rwa [Traces.vecNorm_sq, mul_pow, Traces.vecNorm_sq, he_n, mul_one, show (2 : ℝ) ^ 2 = 4 by norm_num] at h2
  refine le_trans ?_ hrow_sq
  unfold Traces.vecNormSq
  have hBA : B_Q ⊆ A_Q := fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr
    ⟨D.inp.hB_sub_A0 (Finset.mem_filter.mp hw).2, fun hT => (Finset.mem_sdiff.mp (hT_sub hT)).2 (Finset.mem_filter.mp hw).2⟩⟩
  calc ∑ j : {w // w ∈ B_Q}, ‖matRow (cutBoxX D.inp.Q y R_Q B_Q G) i j‖ ^ 2
      = ∑ j ∈ Finset.univ.filter (fun w : {u // u ∈ A_Q} => w.1 ∈ B_Q),
          ‖((scatteringMat (cutBoxD D.inp.Q y) A_Q G - 1)ᴴ *ᵥ e_i) j‖ ^ 2 := by
        refine Finset.sum_bij (fun j _ => (⟨j.1, hBA j.2⟩ : {u // u ∈ A_Q}))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
          (fun w hw => ⟨⟨w.1, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
          (fun j _ => ?_)
        have hmul : ((scatteringMat (cutBoxD D.inp.Q y) A_Q G - 1)ᴴ *ᵥ e_i) ⟨j.1, hBA j.2⟩ =
            star ((scatteringMat (cutBoxD D.inp.Q y) A_Q G - 1) ⟨i.1, hiA⟩ ⟨j.1, hBA j.2⟩) := by
          simp only [Matrix.mulVec, dotProduct, e_i, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply]
        rw [hmul, norm_star]
        have hne : (⟨i.1, hiA⟩ : {u // u ∈ A_Q}) ≠ ⟨j.1, hBA j.2⟩ := fun h => by
          have hij : i.1.1 = j.1.1 := congrArg (fun z => z.1.1) h
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp i.2).2).2 (Finset.mem_union_left _ (hij ▸ (Finset.mem_filter.mp j.2).2))
        simp [matRow, cutBoxX, scatteringMat, submat, Matrix.sub_apply, hne]; ring
    _ ≤ ∑ j : {w // w ∈ A_Q}, ‖((scatteringMat (cutBoxD D.inp.Q y) A_Q G - 1)ᴴ *ᵥ e_i) j‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

/-- Bundled execution context for a concrete cut-box adaptive heat clearing run. -/
structure HeatExecCtx (L : ℕ) [NeZero L] where
  D : HeatEntryData L
  ht_ok : HeatExecClockOK D.c_D D.C_in D.C_met D.inp.A_bound D.inp.B0 D.inp.lam D.inp.t
  hpos : D.inp.t_f < D.inp.lam ^ 2
  hloc_score : ∀ (T_ext : Finset (Torus3D L)), T_ext ⊆ D.inp.A0 \ D.inp.B →
    (T_ext.card : ℝ) ≤ D.inp.t ^ (-(1 + ehPar)) →
    ∀ (y : Torus3D L → ℂ) (E : ℝ) (G : Matrix {x // x ∈ D.inp.Q} {x // x ∈ D.inp.Q} ℂ)
      {β α : ℝ}, 0 ≤ β → 0 ≤ α →
      (∀ x ∈ D.inp.Q, x ∉ D.inp.A0 \ T_ext → (y x).im = 0) →
      (∀ x ∈ D.inp.A0 \ T_ext, D.c_D * D.inp.t ≤ -(y x).im ∧ -(y x).im ≤ D.C_in * D.inp.t) →
      cutSchrodingerMat L D.inp.Q y E * G = 1 → G * cutSchrodingerMat L D.inp.Q y E = 1 →
      ∀ (hM : (regMat (cutBoxX D.inp.Q y (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) G)
        (weightedGreenCol (cutBoxD D.inp.Q y) (qFilter D.inp.Q D.inp.B) G) β α).PosDef)
        (i : {x // x ∈ qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))}),
        2 * D.inp.t ^ (1 + ePar) ≤ rowScore (cutBoxX D.inp.Q y (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) G)
          (weightedGreenCol (cutBoxD D.inp.Q y) (qFilter D.inp.Q D.inp.B) G) β α hM i →
        ∃ b ∈ D.inp.B, (torusL1Dist L i.1.1 b : ℝ) ≤ (1 / 2 : ℝ) * D.inp.t ^ (-4 : ℝ)
  htau_Jmax : scheduleTau D.inp.t (Nat.ceil (4 * (1 + logClock D.inp.t)) + 4) ≤ Real.exp (-2 * D.inp.t ^ (-(106 / 100 : ℝ)))

namespace HeatExecCtx

variable {L : ℕ} [NeZero L] (ctx : HeatExecCtx L)

lemma ht1 : ctx.D.inp.t ≤ 1 := ctx.ht_ok.1.1.trans (by norm_num)
def P_ext : FiniteProductSpace {x // x ∈ ctx.D.extCoords} (fun _ => Bool) := heatExtProductSpace ctx.D ctx.ht1 ctx.hpos
def J_max : ℕ := Nat.ceil (4 * (1 + logClock ctx.D.inp.t)) + 4
def M_init : ℕ := Nat.ceil (ctx.D.C_in * ctx.D.inp.t ^ (-6040 : ℝ)) + 1
def M_child : ℕ := Nat.ceil (4 * ctx.D.inp.t ^ (-80 : ℝ)) + 1
def N : ℕ := Nat.floor (ctx.D.inp.t ^ (-(1 + ehPar)))
def N_ext : ℕ := Nat.ceil (ctx.D.inp.t ^ (-(5 / 1000 : ℝ))) + 1
def N_prim : ℕ := ctx.N - ctx.N_ext
def l : ℝ := ctx.D.inp.t ^ (1 + ePar)
def H_val : ℝ := ctx.D.inp.t ^ (1 + deltaPar)

/-- Canonical deterministic initial dyadic cell table. -/
def initCells : Fin ctx.M_init → Option (ℝ × ℝ × ℝ) :=
  initTab ctx.D ctx.M_init

lemma initCells_spec :
    (∀ idx c, ctx.initCells idx = some c →
      ctx.D.E_lo ≤ c.1 ∧ c.1 ≤ c.2.1 ∧ c.2.1 ≤ ctx.D.E_hi ∧ 0 < c.2.2 ∧ c.2.2 ≤ 1 ∧ c.2.1 - c.1 ≤ c.2.2 ∧
      (∃ C_G0 : ℝ, 0 ≤ C_G0 ∧ c.2.2 * C_G0 ≤ ctx.D.inp.t ^ (5900 : ℕ) ∧
        ∀ E ∈ Set.Icc c.1 c.2.1, OpNormLe (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 E)⁻¹ C_G0) ∧
      (∀ E ∈ Set.Icc c.1 c.2.1, ∀ E' ∈ Set.Icc c.1 c.2.1,
        OpNormLe (submat ((cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 E')⁻¹ - (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 E)⁻¹)
          (qFilter ctx.D.inp.Q ctx.D.inp.A0) (qFilter ctx.D.inp.Q ctx.D.inp.A0)) (ctx.D.inp.t ^ (5800 : ℕ)))) ∧
    (∀ E ∈ Set.Icc ctx.D.E_lo ctx.D.E_hi, ∃ idx c, ctx.initCells idx = some c ∧ E ∈ Set.Icc c.1 c.2.1) :=
  initTab_spec ctx.D ctx.ht_ok.1

/-- Canonical deterministic list of all queryable exterior coordinates. -/
def extCoordList : List {x // x ∈ ctx.D.extCoords} :=
  SiteOrd.sortBy (fun x => SiteOrd.key (StageTrans.unwrappedAnchor ctx.D.inp.B) x.1) Finset.univ.toList

lemma mem_extCoordList (x : {w // w ∈ ctx.D.extCoords}) : x ∈ ctx.extCoordList := by
  unfold extCoordList
  exact (SiteOrd.sortBy_perm _ _).mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ x))

/-- Canonical post-core Hamiltonian diagonal for a prestate `y`. -/
def ySharpOf (y : Torus3D L → ℂ) : Torus3D L → ℂ :=
  fun w => if w ∈ ctx.D.inp.B then (ctx.D.y_core_fin w : ℂ) else y w

/-- Canonical deterministic child subdivision at a checkpoint, with slot `0` reserved (`none`)
for the exit region `[lo, hi] \ ⋃_{idx > 0} children idx`. -/
def childSubdivAt (_T_ext : Finset (Torus3D L)) (y : Torus3D L → ℂ) (lo hi α : ℝ) :
    Fin ctx.M_child → Option (ℝ × ℝ) :=
  childTab ctx.D (ctx.ySharpOf y) lo hi α ctx.M_child

lemma childSubdivAt_spec (T_ext : Finset (Torus3D L)) (y : Torus3D L → ℂ) {lo hi α : ℝ}
    (hT_sub : T_ext ⊆ ctx.D.extCoords) (hT_card : (T_ext.card : ℝ) ≤ ctx.D.inp.t ^ (-(1 + ehPar)))
    (hT_loc : ∀ x ∈ T_ext, ∃ b ∈ ctx.D.inp.B, (torusL1Dist L x b : ℝ) ≤ ctx.D.inp.t ^ (-4 : ℝ))
    (hy_bd : ∀ x ∈ ctx.D.inp.Q, ‖ctx.ySharpOf y x‖ ≤ ctx.D.C_in)
    (hreal : ∀ x ∈ ctx.D.inp.Q, x ∉ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T_ext) → (ctx.ySharpOf y x).im = 0)
    (hdamp : ∀ x ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T_ext), ctx.D.c_D * ctx.D.inp.t ≤ -(ctx.ySharpOf y x).im)
    (hlo : ctx.D.E_lo ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ ctx.D.E_hi) (hα : 0 < α) :
    ctx.childSubdivAt T_ext y lo hi α ⟨0, Nat.succ_pos _⟩ = none ∧
    (∀ idx p, ctx.childSubdivAt T_ext y lo hi α idx = some p → lo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ hi ∧ p.2 - p.1 ≤ α) ∧
    (∀ E ∈ Set.Icc lo hi, (∀ idx p, ctx.childSubdivAt T_ext y lo hi α idx = some p → E ∉ Set.Icc p.1 p.2) →
      OpNormLe (cutSchrodingerMat L ctx.D.inp.Q (ctx.ySharpOf y) E)⁻¹ α⁻¹) := by
  exact childTab_spec ctx.D ctx.ht_ok.1 T_ext hT_sub hT_card hT_loc (ctx.ySharpOf y) hy_bd hreal hdamp
    hlo hle hhi hα

/-- Safe wrapper computing `rowScore` on `Q` for any cut-box state `(T_ext, y, G, β, α)`. -/
def safeRowScore (T_ext : Finset (Torus3D L)) (y : Torus3D L → ℂ)
    (G : Matrix {w // w ∈ ctx.D.inp.Q} {w // w ∈ ctx.D.inp.Q} ℂ) (β α : ℝ)
    (i : {w // w ∈ ctx.D.inp.Q}) : ℝ :=
  open Classical in
  let R_Q := qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T_ext))
  let B_Q := qFilter ctx.D.inp.Q ctx.D.inp.B
  if hM : (regMat (cutBoxX ctx.D.inp.Q y R_Q B_Q G) (weightedGreenCol (cutBoxD ctx.D.inp.Q y) B_Q G) β α).PosDef then
    if hi : i ∈ R_Q then
      rowScore (cutBoxX ctx.D.inp.Q y R_Q B_Q G) (weightedGreenCol (cutBoxD ctx.D.inp.Q y) B_Q G) β α hM ⟨i, hi⟩
    else 0
  else 0

/-- Safe wrapper computing `scorePotential` on `Q` for any cut-box state `(T_ext, y, G, β, α)`. -/
def safeScorePhi (T_ext : Finset (Torus3D L)) (y : Torus3D L → ℂ)
    (G : Matrix {w // w ∈ ctx.D.inp.Q} {w // w ∈ ctx.D.inp.Q} ℂ) (β α : ℝ) : ℝ :=
  open Classical in
  let R_Q := qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T_ext))
  let B_Q := qFilter ctx.D.inp.Q ctx.D.inp.B
  if hM : (regMat (cutBoxX ctx.D.inp.Q y R_Q B_Q G) (weightedGreenCol (cutBoxD ctx.D.inp.Q y) B_Q G) β α).PosDef then
    scorePotential (cutBoxX ctx.D.inp.Q y R_Q B_Q G) (weightedGreenCol (cutBoxD ctx.D.inp.Q y) B_Q G) β α ctx.l hM
  else 0

lemma safeScorePhi_ge (T_ext : Finset (Torus3D L)) (y : Torus3D L → ℂ)
    (G : Matrix {w // w ∈ ctx.D.inp.Q} {w // w ∈ ctx.D.inp.Q} ℂ) {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α) :
    -(10 * ctx.l * ctx.D.inp.t ^ (-nuPar)) ≤ ctx.safeScorePhi T_ext y G β α := by
  classical
  unfold safeScorePhi; dsimp only
  split_ifs with hM
  · have htot : totalScore (cutBoxX ctx.D.inp.Q y (qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T_ext)))
        (qFilter ctx.D.inp.Q ctx.D.inp.B) G)
        (weightedGreenCol (cutBoxD ctx.D.inp.Q y) (qFilter ctx.D.inp.Q ctx.D.inp.B) G) β α hM ≤ ctx.D.inp.t ^ (-nuPar) := by
      refine (rowScore_basic_bounds _ _ hβ hα hM).2.2.2.trans ?_
      have hcard : (Fintype.card {k // k ∈ qFilter ctx.D.inp.Q ctx.D.inp.B} : ℝ) ≤ (ctx.D.inp.B.card : ℝ) := by
        rw [Fintype.card_coe]; exact_mod_cast (Finset.card_le_card_of_injOn Subtype.val
          (fun w hw => (Finset.mem_filter.mp hw).2) (fun _ _ _ _ h => Subtype.ext h))
      exact hcard.trans ctx.D.inp.hB_card
    have hm_nn := (rowScore_basic_bounds (cutBoxX ctx.D.inp.Q y (qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T_ext)))
        (qFilter ctx.D.inp.Q ctx.D.inp.B) G)
        (weightedGreenCol (cutBoxD ctx.D.inp.Q y) (qFilter ctx.D.inp.Q ctx.D.inp.B) G) hβ hα hM).1
    exact (scorePotential_basic_props _ (fun _ => (0 : ℝ)) (Real.rpow_nonneg ctx.D.inp.ht_pos.le (1 + ePar))).1 hm_nn htot
  · unfold HeatExecCtx.l
    have := Real.rpow_pos_of_pos ctx.D.inp.ht_pos (1 + ePar)
    have := Real.rpow_pos_of_pos ctx.D.inp.ht_pos (-nuPar)
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 10) ‹0 < ctx.D.inp.t ^ (1 + ePar)›) ‹0 < ctx.D.inp.t ^ (-nuPar)›]

lemma safeScorePhi_le (T_ext : Finset (Torus3D L)) (y : Torus3D L → ℂ)
    (G : Matrix {w // w ∈ ctx.D.inp.Q} {w // w ∈ ctx.D.inp.Q} ℂ) {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α) :
    ctx.safeScorePhi T_ext y G β α ≤ ctx.D.inp.t ^ (-nuPar) := by
  classical
  unfold safeScorePhi; dsimp only
  split_ifs with hM
  · unfold scorePotential scoreSqSum totalScore
    have hb := rowScore_basic_bounds (cutBoxX ctx.D.inp.Q y (qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T_ext)))
        (qFilter ctx.D.inp.Q ctx.D.inp.B) G)
        (weightedGreenCol (cutBoxD ctx.D.inp.Q y) (qFilter ctx.D.inp.Q ctx.D.inp.B) G) hβ hα hM
    have hsq : ∑ i, (rowScore _ _ β α hM i) ^ 2 ≤ ∑ i, rowScore _ _ β α hM i :=
      Finset.sum_le_sum fun i _ => by nlinarith [hb.1 i, hb.2.1 i]
    have htot : ∑ i, rowScore _ _ β α hM i ≤ ctx.D.inp.t ^ (-nuPar) := by
      refine hb.2.2.2.trans ?_
      have hcard : (Fintype.card {k // k ∈ qFilter ctx.D.inp.Q ctx.D.inp.B} : ℝ) ≤ (ctx.D.inp.B.card : ℝ) := by
        rw [Fintype.card_coe]; exact_mod_cast (Finset.card_le_card_of_injOn Subtype.val
          (fun w hw => (Finset.mem_filter.mp hw).2) (fun _ _ _ _ h => Subtype.ext h))
      exact hcard.trans ctx.D.inp.hB_card
    have hnn : 0 ≤ 10 * ctx.l * ∑ i, rowScore _ _ β α hM i :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg ctx.D.inp.ht_pos.le _)) (Finset.sum_nonneg fun i _ => hb.1 i)
    linarith
  · exact Real.rpow_nonneg ctx.D.inp.ht_pos.le _

lemma safeScorePhi_nonpos_of_cap (T_ext : Finset (Torus3D L)) (y : Torus3D L → ℂ)
    (G : Matrix {w // w ∈ ctx.D.inp.Q} {w // w ∈ ctx.D.inp.Q} ℂ) {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hcap : ∀ i : {w // w ∈ ctx.D.inp.Q}, ctx.safeRowScore T_ext y G β α i ≤ 8 * ctx.l) :
    ctx.safeScorePhi T_ext y G β α ≤ 0 := by
  classical
  unfold safeScorePhi; dsimp only
  split_ifs with hM
  · refine (scorePotential_basic_props _ (fun _ => (0 : ℝ)) (r_star := 0) (Real.rpow_nonneg ctx.D.inp.ht_pos.le (1 + ePar))).2.1 (fun i => ?_)
    have hi := hcap i.1
    unfold safeRowScore at hi; dsimp only at hi
    rw [dite_eq_left hM, dite_eq_left i.2] at hi
    unfold HeatExecCtx.l at hi
    exact ⟨(rowScore_basic_bounds _ _ hβ hα hM).1 i, by linarith [Real.rpow_pos_of_pos ctx.D.inp.ht_pos (1 + ePar)]⟩
  · exact le_rfl

end HeatExecCtx

end ConcreteHeatContext

/-!
================================================================================
## Section 3B: Concrete `RichHeatState`, `advanceLevels`, `mkConcreteHeatProc`
& Pathwise Invariants
================================================================================
-/

section ConcreteHeatStateMachine

variable {L : ℕ} [NeZero L] (ctx : HeatExecCtx L)

/-- Full internal state of one prescribed adaptive heat branch. -/
structure RichHeatState where
  status : HeatStopStatus
  readSet : Finset {x // x ∈ ctx.D.extCoords}
  yCur : Torus3D L → ℂ
  initLo : ℝ
  initHi : ℝ
  rho0 : ℝ
  E_cur : ℝ
  cellLo : ℝ
  cellHi : ℝ
  tau : ℝ
  beta : ℝ
  level : ℕ
  G_full : Matrix {x // x ∈ ctx.D.inp.Q} {x // x ∈ ctx.D.inp.Q} ℂ
  isExtra : Bool
  nextPivot : Option {x // x ∈ ctx.D.extCoords}
  queue : List ({x // x ∈ ctx.D.extCoords} × ℕ)
  blockOrigin : Torus3D L
  blockRevs : Finset {x // x ∈ ctx.D.extCoords}
  revCenters : Finset {x // x ∈ ctx.D.extCoords}
  extraCount : ℕ
  extraRevCount : ℕ
  primCount : ℕ
  primDefectSq : ℝ
  /-- Frozen column record `histH i x`: value of `hCur i (extInQ D x)` at the exact prestep when `x` was queried. -/
  histH : {w // w ∈ ctx.D.inp.Q} → {x // x ∈ ctx.D.extCoords} → ℂ
  /-- Cumulative pure-heat normalized score increment `∑ (m'_i - m_i) / l` for each row `i`. -/
  cumScoreInc : {w // w ∈ ctx.D.inp.Q} → ℝ
  /-- Snapshot of `cumScoreInc` at the most recent ridge/checkpoint parameter move. -/
  baseScoreInc : {w // w ∈ ctx.D.inp.Q} → ℝ
  /-- Current Lyapunov potential value `Φ`. -/
  phiVal : ℝ
  /-- Excluded child intervals when completed on an intermediate-level exit region (`none` at `J_max`). -/
  exitExcl : Option (Fin ctx.M_child → Option (ℝ × ℝ))

/-- Exterior edited site Finset `T_ext ⊆ D.extCoords` of a rich state. -/
def RichHeatState.T_ext (r : RichHeatState ctx) : Finset (Torus3D L) :=
  r.readSet.image Subtype.val

/-- Rescaled active masked resolvent `h_cur = √t • maskActive D T_ext G_full`. -/
def RichHeatState.hCur (r : RichHeatState ctx) : Matrix {w // w ∈ ctx.D.inp.Q} {w // w ∈ ctx.D.inp.Q} ℂ :=
  (Real.sqrt ctx.D.inp.t : ℂ) • maskActive ctx.D r.T_ext r.G_full

/-- Column-active rescaled row entry `liveRow r i j`:
keeps row `i` unmasked even after `i` is heated, while masking columns to `A₀ \ T_ext`. -/
def RichHeatState.liveRow (r : RichHeatState ctx) (i j : {w // w ∈ ctx.D.inp.Q}) : ℂ :=
  if j.1 ∈ ctx.D.inp.A0 \ r.T_ext then (Real.sqrt ctx.D.inp.t : ℂ) * r.G_full i j else 0

/-- Frozen-column row vector `r^{fr}_i`: freezes each queried pivot column
at its pre-query value `histH i x` while keeping all other active columns live in `liveRow` (even after `i` is heated). -/
def RichHeatState.frozenRow (r : RichHeatState ctx) (i : {w // w ∈ ctx.D.inp.Q}) :
    {w // w ∈ ctx.D.inp.Q} → ℂ :=
  fun j =>
    if hj : j.1 ∈ ctx.D.extCoords then
      if ⟨j.1, hj⟩ ∈ r.readSet then r.histH i ⟨j.1, hj⟩ else r.liveRow ctx i j
    else r.liveRow ctx i j

/-- Projection of `RichHeatState` onto `AdaptiveHeat.HeatBranchState`. -/
def projBranchState (r : RichHeatState ctx) : HeatBranchState L ctx.D where
  status := r.status
  readSet := r.readSet
  yCur := r.yCur
  E_cur := r.E_cur
  cellLo := r.cellLo
  cellHi := r.cellHi
  rho := r.rho0
  tau := r.tau
  beta := r.beta
  level := r.level
  G_cur := maskActive ctx.D r.T_ext r.G_full
  isExtra := r.isExtra
  revCenters := r.revCenters
  extraCount := r.extraCount
  extraRevCount := r.extraRevCount
  primCount := r.primCount
  primDefectSq := r.primDefectSq
  scores := ctx.safeRowScore r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau)
  phiCur := r.phiVal

/-- Dummy stopped rich state used for dead initial cells. -/
def deadRichState : RichHeatState ctx where
  status := .deadBranch
  readSet := ∅
  yCur := ctx.D.inp.y0
  initLo := ctx.D.E_lo
  initHi := ctx.D.E_hi
  rho0 := 1
  E_cur := (ctx.D.E_lo + ctx.D.E_hi) / 2
  cellLo := ctx.D.E_lo
  cellHi := ctx.D.E_hi
  tau := 1
  beta := ctx.D.inp.t ^ (-10 : ℝ)
  level := 0
  G_full := 0
  isExtra := false
  nextPivot := none
  queue := []
  blockOrigin := SiteOrd.firstSite ctx.D.inp.B
  blockRevs := ∅
  revCenters := ∅
  extraCount := 0
  extraRevCount := 0
  primCount := 0
  primDefectSq := 0
  histH := fun _ _ => 0
  cumScoreInc := fun _ => 0
  baseScoreInc := fun _ => 0
  phiVal := 0
  exitExcl := none

/-- Check whether `(P1)` (live spatial cap on `K × K`) holds on `G`. -/
def checkP1 (G : Matrix {w // w ∈ ctx.D.inp.Q} {w // w ∈ ctx.D.inp.Q} ℂ) : Bool :=
  open Classical in
  decide (∀ i j : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ heatNearSet ctx.D.inp → j.1 ∈ heatNearSet ctx.D.inp →
    (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * ‖G i j‖ ≤ ctx.D.inp.κ.val * (2 * ctx.D.inp.A_bound))

lemma checkP1_le {G : Matrix {w // w ∈ ctx.D.inp.Q} {w // w ∈ ctx.D.inp.Q} ℂ} (h : checkP1 ctx G = true) :
    ∀ i j : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ heatNearSet ctx.D.inp → j.1 ∈ heatNearSet ctx.D.inp →
      (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * ‖G i j‖ ≤ 2 * ctx.D.inp.A_bound := by
  have hA := ctx.D.inp.hA_ge1
  unfold checkP1 at h
  exact fun i j hi hj => (of_decide_eq_true h i j hi hj).trans (ctx.D.inp.κ.mul_le (by positivity))

/-- Check whether `(P2_fr)` (frozen row `ℓ⁴` cap on `K`) holds on `r`. -/
def checkP2 (r : RichHeatState ctx) : Bool :=
  open Classical in
  decide (∀ i : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ heatNearSet ctx.D.inp →
    lpNorm4 (r.frozenRow ctx i) ≤ ctx.D.inp.κ.val * (2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4)))

lemma checkP2_le {r : RichHeatState ctx} (h : checkP2 ctx r = true) :
    ∀ i : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ heatNearSet ctx.D.inp →
      lpNorm4 (r.frozenRow ctx i) ≤ 2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4) := by
  have hA := ctx.D.inp.hA_ge1; have ht := ctx.D.inp.ht_pos
  unfold checkP2 at h
  exact fun i hi => (of_decide_eq_true h i hi).trans (ctx.D.inp.κ.mul_le (by unfold HeatExecCtx.H_val; positivity))

/-- Check whether `(P4)` (row score cap `≤ 8 l`) holds on `r`. -/
def checkP4 (T_ext : Finset (Torus3D L)) (y : Torus3D L → ℂ)
    (G : Matrix {w // w ∈ ctx.D.inp.Q} {w // w ∈ ctx.D.inp.Q} ℂ) (β α : ℝ) : Bool :=
  open Classical in
  decide (∀ i : {w // w ∈ ctx.D.inp.Q}, ctx.safeRowScore T_ext y G β α i ≤ ctx.D.inp.κ.val * (8 * ctx.l))

lemma checkP4_le {T_ext : Finset (Torus3D L)} {y : Torus3D L → ℂ}
    {G : Matrix {w // w ∈ ctx.D.inp.Q} {w // w ∈ ctx.D.inp.Q} ℂ} {β α : ℝ} (h : checkP4 ctx T_ext y G β α = true) :
    ∀ i : {w // w ∈ ctx.D.inp.Q}, ctx.safeRowScore T_ext y G β α i ≤ 8 * ctx.l := by
  have hl : 0 < ctx.l := Real.rpow_pos_of_pos ctx.D.inp.ht_pos _
  unfold checkP4 at h
  exact fun i => (of_decide_eq_true h i).trans (ctx.D.inp.κ.mul_le (by positivity))

/-- Check pre-primary squared defect stop `(11)` before selecting primary pivot `x`. -/
def selectPrimaryOrFail (r : RichHeatState ctx) (x : {w // w ∈ ctx.D.extCoords}) : RichHeatState ctx :=
  open Classical in
  let Ux := heatDefect (ctx.D.inp.b_ext x.1) ctx.D.inp.t (ctx.D.inp.r_ext x.1) (r.G_full (extInQ ctx.D x) (extInQ ctx.D x))
  if r.primDefectSq + ‖Ux‖ ^ 2 ≤ ctx.D.inp.κ.val * ctx.D.inp.t ^ (-1 + (26 / 100 : ℝ) * deltaPar) then
    { r with status := .active, isExtra := false, nextPivot := some x, blockOrigin := x.1, queue := [], blockRevs := ∅ }
  else
    { r with status := .numFail, isExtra := false, nextPivot := none }

/-- Pop the first unread coordinate from the extra queue `q`, returning `(nextEntry?, rest)`. -/
def popUnreadQueue (readSet : Finset {x // x ∈ ctx.D.extCoords}) :
    List ({x // x ∈ ctx.D.extCoords} × ℕ) → Option (({x // x ∈ ctx.D.extCoords} × ℕ) × List ({x // x ∈ ctx.D.extCoords} × ℕ))
  | [] => none
  | (x, d) :: tl =>
      if x ∈ readSet then popUnreadQueue readSet tl else some ((x, d), tl)

lemma popUnreadQueue_spec (readSet : Finset {x // x ∈ ctx.D.extCoords}) :
    ∀ (q : List ({x // x ∈ ctx.D.extCoords} × ℕ)) (p : {x // x ∈ ctx.D.extCoords} × ℕ)
      (tl : List ({x // x ∈ ctx.D.extCoords} × ℕ)),
      popUnreadQueue ctx readSet q = some (p, tl) →
      p.1 ∉ readSet ∧ p ∈ q ∧ ∀ e ∈ tl, e ∈ q := by
  intro q; induction q with
  | nil => intro _ _ h; simp [popUnreadQueue] at h
  | cons hd rest ih =>
    intro p tl h; simp only [popUnreadQueue] at h
    split_ifs at h with hmem
    · obtain ⟨h1, h2, h3⟩ := ih p tl h
      exact ⟨h1, List.mem_cons_of_mem hd h2, fun e he => List.mem_cons_of_mem hd (h3 e he)⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hmem, List.mem_cons_self, fun e he => List.mem_cons_of_mem hd he⟩

lemma popUnreadQueue_none_iff (readSet : Finset {x // x ∈ ctx.D.extCoords}) :
    ∀ (q : List ({x // x ∈ ctx.D.extCoords} × ℕ)),
      popUnreadQueue ctx readSet q = none ↔ ∀ e ∈ q, e.1 ∈ readSet := by
  intro q; induction q with
  | nil => simp [popUnreadQueue]
  | cons hd rest ih =>
    simp only [popUnreadQueue]; split_ifs with hmem
    · rw [ih]; exact ⟨fun h e he => (List.mem_cons.mp he).elim (fun h' => h' ▸ hmem) (h e),
        fun h e he => h e (List.mem_cons_of_mem hd he)⟩
    · exact ⟨fun h => absurd h (by simp), fun h => absurd (h hd List.mem_cons_self) hmem⟩

/-- First unread site, in the order of `extCoordList`, whose score at `(β, ρ τ)` is at least `2 l / κ`. -/
def highAt (r : RichHeatState ctx) (β τ : ℝ) : Option {x // x ∈ ctx.D.extCoords} :=
  open Classical in
  ctx.extCoordList.find? fun x => decide (x ∉ r.readSet ∧
    2 * ctx.l / ctx.D.inp.κ.val ≤ ctx.safeRowScore r.T_ext r.yCur r.G_full β (r.rho0 * τ) (extInQ ctx.D x))

lemma two_l_le : 2 * ctx.l ≤ 2 * ctx.l / ctx.D.inp.κ.val :=
  le_div_self (mul_nonneg zero_le_two (Real.rpow_nonneg ctx.D.inp.ht_pos.le _)) ctx.D.inp.κ.pos ctx.D.inp.κ.hi

lemma highAt_some {r : RichHeatState ctx} {β τ : ℝ} {x : {x // x ∈ ctx.D.extCoords}}
    (h : highAt ctx r β τ = some x) :
    x ∉ r.readSet ∧ 2 * ctx.l ≤ ctx.safeRowScore r.T_ext r.yCur r.G_full β (r.rho0 * τ) (extInQ ctx.D x) := by
  unfold highAt at h
  have h1 := List.find?_some h
  simp only [decide_eq_true_eq] at h1
  exact ⟨h1.1, (two_l_le ctx).trans h1.2⟩

lemma highAt_none {r : RichHeatState ctx} {β τ : ℝ} (h : highAt ctx r β τ = none)
    (x : {x // x ∈ ctx.D.extCoords}) (hx : x ∉ r.readSet) :
    ctx.safeRowScore r.T_ext r.yCur r.G_full β (r.rho0 * τ) (extInQ ctx.D x) < 2 * ctx.l / ctx.D.inp.κ.val := by
  unfold highAt at h
  by_contra hge; push Not at hge
  have h1 := List.find?_eq_none.mp h x (ctx.mem_extCoordList x)
  simp only [decide_eq_true_eq] at h1
  exact h1 ⟨hx, hge⟩

/-- Pivot at the current parameters. -/
def findHighScorePivot (r : RichHeatState ctx) : Option {x // x ∈ ctx.D.extCoords} :=
  highAt ctx r r.beta r.tau

lemma findHighScorePivot_spec {r : RichHeatState ctx} {x : {x // x ∈ ctx.D.extCoords}}
    (h : findHighScorePivot ctx r = some x) :
    x ∉ r.readSet ∧ 2 * ctx.l ≤ ctx.safeRowScore r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau) (extInQ ctx.D x) :=
  highAt_some ctx h

/-- The ridge: `ridgeOf` for the search `highAt`. -/
def ridgePick (r : RichHeatState ctx) (τn : ℝ) : Option (ℝ × ℝ × {x // x ∈ ctx.D.extCoords}) :=
  ridgeOf (highAt ctx r) r.beta r.tau τn

lemma ridgePick_high {r : RichHeatState ctx} {τn : ℝ} (h : (ridgePick ctx r τn).isSome) :
    highAt ctx r ((ridgePick ctx r τn).get h).1 ((ridgePick ctx r τn).get h).2.1 =
      some ((ridgePick ctx r τn).get h).2.2 := ridgeOf_high h

lemma ridgePick_unread {r : RichHeatState ctx} {τn : ℝ} (h : (ridgePick ctx r τn).isSome) :
    ((ridgePick ctx r τn).get h).2.2 ∉ r.readSet := (highAt_some ctx (ridgePick_high ctx h)).1

/-- Factored child checkpoint state to prevent `whnf` term-size blowup in `advanceLevels`. -/
def advanceChildState (r : RichHeatState ctx) (p : ℝ × ℝ) (τ_next : ℝ) : RichHeatState ctx :=
  let E_next := (p.1 + p.2) / 2
  let G_next := (cutSchrodingerMat L ctx.D.inp.Q r.yCur E_next)⁻¹
  let α_next := r.rho0 * τ_next
  { r with
    beta := 0
    tau := τ_next
    baseScoreInc := r.cumScoreInc
    nextPivot := none
    E_cur := E_next
    cellLo := p.1
    cellHi := p.2
    level := r.level + 1
    G_full := G_next
    phiVal := ctx.safeScorePhi r.T_ext r.yCur G_next 0 α_next }

/-- Factored child checkpoint numerical-failure test. -/
def advanceChildFail (r : RichHeatState ctx) (p : ℝ × ℝ) (τ_next : ℝ) : Prop :=
  let r_child := advanceChildState ctx r p τ_next
  checkP1 ctx r_child.G_full = false ∨ checkP2 ctx r_child = false ∨
    checkP4 ctx r.T_ext r.yCur r_child.G_full 0 (r.rho0 * τ_next) = false

/-- Continuous ridge descent + pole-avoidance checkpoint recursion
when `r.status = .active` and the extra queue is empty. -/
def advanceLevels (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) :
    ℕ → RichHeatState ctx → RichHeatState ctx
  | 0, r =>
      if h : ∃ x, findHighScorePivot ctx r = some x then
        selectPrimaryOrFail ctx r (Classical.choose h)
      else
        { r with status := .completed, nextPivot := none, exitExcl := none }
  | fuel + 1, r =>
      open Classical in
      match findHighScorePivot ctx r with
      | some x => selectPrimaryOrFail ctx r x
      | none =>
          if hlev : r.level < ctx.J_max then
            let τ_next := scheduleTau ctx.D.inp.t (r.level + 1)
            if hcond : (ridgePick ctx r τ_next).isSome then
              let β' := ((ridgePick ctx r τ_next).get hcond).1
              let τ' := ((ridgePick ctx r τ_next).get hcond).2.1
              let x := ((ridgePick ctx r τ_next).get hcond).2.2
              let r₁ : RichHeatState ctx :=
                { r with
                  beta := β', tau := τ', baseScoreInc := r.cumScoreInc, nextPivot := none,
                  phiVal := ctx.safeScorePhi r.T_ext r.yCur r.G_full β' (r.rho0 * τ') }
              selectPrimaryOrFail ctx r₁ x
            else
              let r_chk : RichHeatState ctx :=
                { r with
                  beta := 0, tau := τ_next, baseScoreInc := r.cumScoreInc, nextPivot := none,
                  phiVal := ctx.safeScorePhi r.T_ext r.yCur r.G_full 0 (r.rho0 * τ_next) }
              if r.level + 1 = ctx.J_max then
                { r_chk with status := .completed, nextPivot := none, exitExcl := none }
              else
                let α_next := r.rho0 * τ_next
                let childIdx := a.2 ⟨r.level, hlev⟩
                if childIdx.val = 0 then
                  { r_chk with
                    status := .completed, nextPivot := none,
                    exitExcl := some (ctx.childSubdivAt r.T_ext r.yCur r.cellLo r.cellHi α_next) }
                else
                  match ctx.childSubdivAt r.T_ext r.yCur r.cellLo r.cellHi α_next childIdx with
                  | none => { r_chk with status := .deadBranch, nextPivot := none }
                  | some p =>
                      if ctx.D.E_lo < p.2 ∧ p.1 < ctx.D.E_hi then
                        let r_child := advanceChildState ctx r p τ_next
                        if advanceChildFail ctx r p τ_next then
                          { r_child with status := .numFail, nextPivot := none }
                        else
                          advanceLevels a fuel r_child
                      else
                        { r_chk with status := .deadBranch, nextPivot := none }
          else
            { r with status := .completed, nextPivot := none, exitExcl := none }

/-- Initial rich state for prescribed branch address `a : HeatBranchAddr`. -/
def richInit (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) : RichHeatState ctx :=
  open Classical in
  match ctx.initCells a.1 with
  | none => deadRichState ctx
  | some c =>
      if ctx.D.E_lo < c.2.1 ∧ c.1 < ctx.D.E_hi then
        let E0 := (c.1 + c.2.1) / 2
        let G0 := (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 E0)⁻¹
        let β0 := ctx.D.inp.t ^ (-10 : ℝ)
        let r0 : RichHeatState ctx :=
          { status := .active
            readSet := ∅
            yCur := ctx.D.inp.y0
            initLo := c.1
            initHi := c.2.1
            rho0 := c.2.2
            E_cur := E0
            cellLo := c.1
            cellHi := c.2.1
            tau := 1
            beta := β0
            level := 0
            G_full := G0
            isExtra := false
            nextPivot := none
            queue := []
            blockOrigin := SiteOrd.firstSite ctx.D.inp.B
            blockRevs := ∅
            revCenters := ∅
            extraCount := 0
            extraRevCount := 0
            primCount := 0
            primDefectSq := 0
            histH := fun _ _ => 0
            cumScoreInc := fun _ => 0
            baseScoreInc := fun _ => 0
            phiVal := ctx.safeScorePhi ∅ ctx.D.inp.y0 G0 β0 c.2.2
            exitExcl := none }
        advanceLevels ctx a ctx.J_max r0
      else deadRichState ctx

/-- Factored mid-step state after querying `(c, s)` (before stop classification & ridge descent). -/
def richStepMid (r : RichHeatState ctx) (c : {x // x ∈ ctx.D.extCoords}) (s : Bool) : RichHeatState ctx :=
  open Classical in
  let y' : Torus3D L → ℂ := Function.update r.yCur c.1
    (((if s then heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f else -heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f : ℝ) : ℂ))
  let ξ := heatXi ctx.D.inp.t (heatDelta (ctx.D.inp.b_ext c.1) ctx.D.inp.lam ctx.D.inp.t_f s) (ctx.D.inp.r_ext c.1)
  let G' := heatUpdatedG r.G_full (extInQ ctx.D c) ξ
  let read' := insert c r.readSet
  let T' := read'.image Subtype.val
  let isRev := heatIsReversal (ctx.D.inp.b_ext c.1) s
  let rev' := if isRev then insert c r.revCenters else r.revCenters
  let blockRevs' := if ctx.D.inp.t ^ aPar < ctx.D.inp.lam ∧ isRev = true then insert c r.blockRevs else r.blockRevs
  let extCnt' := if r.isExtra then r.extraCount + 1 else r.extraCount
  let extRevCnt' := if r.isExtra ∧ isRev then r.extraRevCount + 1 else r.extraRevCount
  let primCnt' := if r.isExtra then r.primCount else r.primCount + 1
  let Uc := heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1) (r.G_full (extInQ ctx.D c) (extInQ ctx.D c))
  let primDef' := if r.isExtra then r.primDefectSq else r.primDefectSq + ‖Uc‖ ^ 2
  let histH' : {w // w ∈ ctx.D.inp.Q} → {x // x ∈ ctx.D.extCoords} → ℂ :=
    fun i x => if x = c then r.liveRow ctx i (extInQ ctx.D c) else r.histH i x
  let α := r.rho0 * r.tau
  let mOld := ctx.safeRowScore r.T_ext r.yCur r.G_full r.beta α
  let mNew := ctx.safeRowScore T' y' G' r.beta α
  let cumInc' : {w // w ∈ ctx.D.inp.Q} → ℝ := fun i =>
    if i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T') then r.cumScoreInc i + (mNew i - mOld i) / ctx.l else r.cumScoreInc i
  let phiMid := ctx.safeScorePhi T' y' G' r.beta α
  let hopDepth : ℕ := if r.isExtra then (match r.queue with | [] => 0 | (_, d) :: _ => d) else 0
  let qTail : List ({x // x ∈ ctx.D.extCoords} × ℕ) := if r.isExtra then r.queue.tail else r.queue
  let addedQ : List ({x // x ∈ ctx.D.extCoords} × ℕ) :=
    if ctx.D.inp.t ^ aPar < ctx.D.inp.lam ∧ isRev = true then
      (ctx.extCoordList.filter fun w =>
        decide (w ∉ read' ∧ (torusL1Dist L w.1 c.1 : ℝ) ≤ (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ))).map
        fun w => (w, hopDepth + 1)
    else []
  { r with
    readSet := read'
    yCur := y'
    G_full := G'
    queue := qTail ++ addedQ
    blockRevs := blockRevs'
    revCenters := rev'
    extraCount := extCnt'
    extraRevCount := extRevCnt'
    primCount := primCnt'
    primDefectSq := primDef'
    histH := histH'
    cumScoreInc := cumInc'
    phiVal := phiMid
    nextPivot := none }

/-- Factored post-step numerical stop condition on `rMid = richStepMid ctx r c s`. -/
def richStepNumFailCond (rMid : RichHeatState ctx) : Prop :=
  (ctx.D.inp.t ^ aPar < ctx.D.inp.lam ∧
    (ctx.D.inp.t ^ (-(4 / 1000 : ℝ)) ≤ (rMid.revCenters.card : ℝ) ∨
     ctx.D.inp.t ^ (-(5 / 1000 : ℝ)) ≤ (rMid.extraCount : ℝ) ∨
     ctx.D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) ≤ (rMid.extraRevCount : ℝ))) ∨
  checkP1 ctx rMid.G_full = false ∨ checkP2 ctx rMid = false ∨
  checkP4 ctx rMid.T_ext rMid.yCur rMid.G_full rMid.beta (rMid.rho0 * rMid.tau) = false ∨
  ctx.N ≤ rMid.readSet.card

/-- One step of `RichHeatState` given active pivot `c` and binary reply `s`. -/
def richStepWith (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (r : RichHeatState ctx) (c : {x // x ∈ ctx.D.extCoords}) (s : Bool) : RichHeatState ctx :=
  open Classical in
  let rMid := richStepMid ctx r c s
  if (projBranchState ctx r).spatialStopTriggered c s then
    { rMid with status := .spatialFail }
  else if richStepNumFailCond ctx rMid then
    { rMid with status := .numFail }
  else
    match popUnreadQueue ctx rMid.readSet rMid.queue with
    | some ((xNext, dNext), qRest) =>
        { rMid with status := .active, isExtra := true, nextPivot := some xNext, queue := (xNext, dNext) :: qRest }
    | none =>
        advanceLevels ctx a (ctx.J_max - rMid.level) { rMid with status := .active, queue := [], blockRevs := ∅ }

/-- Deterministic `k`-step run of `RichHeatState` on `ω : {x // x ∈ D.extCoords} → Bool`. -/
def richRun (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) :
    ℕ → ({x // x ∈ ctx.D.extCoords} → Bool) → RichHeatState ctx
  | 0, _ => richInit ctx a
  | k + 1, ω =>
      let r := richRun a k ω
      if r.status = .active then
        match r.nextPivot with
        | none => r
        | some c => richStepWith ctx a r c (ω c)
      else r

/-- Recover the observed sign vector from `st.yCur` (`0 < (st.yCur x).re ↔ ω x = true`). -/
def recoverAns (st : HeatBranchState L ctx.D) : {x // x ∈ ctx.D.extCoords} → Bool :=
  fun x => decide (0 < (st.yCur x.1).re)

/-- Exact recovery of `RichHeatState` from any reachable `HeatBranchState`. -/
def recoverRich (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) (st : HeatBranchState L ctx.D) :
    RichHeatState ctx :=
  richRun ctx a st.readSet.card (recoverAns ctx st)

/-- `advanceLevels` preserves `readSet`, `yCur`, `histH`, `revCenters`, `extraCount`, `extraRevCount`,
`primCount`, `primDefectSq`, `cumScoreInc`, and ensures `nextPivot = some c → c ∉ readSet`. -/
lemma advanceLevels_basic (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) :
    ∀ (fuel : ℕ) (r : RichHeatState ctx),
      let r' := advanceLevels ctx a fuel r
      r'.readSet = r.readSet ∧ r'.yCur = r.yCur ∧ r'.histH = r.histH ∧
      r'.revCenters = r.revCenters ∧ r'.extraCount = r.extraCount ∧
      r'.extraRevCount = r.extraRevCount ∧ r'.primCount = r.primCount ∧
      r'.primDefectSq = r.primDefectSq ∧ r'.cumScoreInc = r.cumScoreInc ∧
      (∀ c, r'.nextPivot = some c → r'.status = .active ∧ c ∉ r'.readSet ∧ r'.isExtra = false) := by
  intro fuel; induction fuel with
  | zero =>
    intro r; dsimp only [advanceLevels]
    split_ifs with h
    · set x := Classical.choose h
      have hc : findHighScorePivot ctx r = some x := Classical.choose_spec h
      have hsp := findHighScorePivot_spec ctx hc
      unfold selectPrimaryOrFail; dsimp only; split_ifs <;> refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun c hc' => ?_⟩
      · simp only [Option.some.injEq] at hc'; subst hc'; exact ⟨rfl, hsp.1, rfl⟩
      · simp at hc'
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun c hc => by simp at hc⟩
  | succ f ih =>
    intro r; dsimp only [advanceLevels]
    cases hfp : findHighScorePivot ctx r with
    | some x =>
      have hsp := findHighScorePivot_spec ctx hfp
      unfold selectPrimaryOrFail; dsimp only; split_ifs <;> refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun c hc' => ?_⟩
      · simp only [Option.some.injEq] at hc'; subst hc'; exact ⟨rfl, hsp.1, rfl⟩
      · simp at hc'
    | none =>
      dsimp only
      split_ifs with hlev hcond hJ h0
      · have hsp := ridgePick_unread ctx hcond
        unfold selectPrimaryOrFail; dsimp only; split_ifs <;> refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun c hc' => ?_⟩
        · simp only [Option.some.injEq] at hc'; subst hc'; exact ⟨rfl, hsp, rfl⟩
        · simp at hc'
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => by simp at h⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => by simp at h⟩
      · cases hch : ctx.childSubdivAt r.T_ext r.yCur r.cellLo r.cellHi (r.rho0 * scheduleTau ctx.D.inp.t (r.level + 1)) (a.2 ⟨r.level, hlev⟩) with
        | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => by simp at h⟩
        | some p =>
          dsimp only; split_ifs
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => by simp at h⟩
          · exact ih (advanceChildState ctx r p (scheduleTau ctx.D.inp.t (r.level + 1)))
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => by simp at h⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => by simp at h⟩

private lemma advanceLevels_active_nextPivot_isSome (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) :
    ∀ (f : ℕ) (r : RichHeatState ctx), (advanceLevels ctx a f r).status = .active →
      (advanceLevels ctx a f r).nextPivot.isSome := by
  intro f; induction f with
  | zero =>
    intro r ha; dsimp only [advanceLevels] at ha ⊢
    split_ifs at ha ⊢ with h
    · unfold selectPrimaryOrFail at ha ⊢; dsimp only at ha ⊢; split_ifs at ha ⊢; simp_all
  | succ f' ih' =>
    intro r ha; dsimp only [advanceLevels] at ha ⊢
    cases hfp : findHighScorePivot ctx r with
    | some x => rw [hfp] at ha; unfold selectPrimaryOrFail at ha ⊢; dsimp only at ha ⊢; split_ifs at ha ⊢; simp_all
    | none =>
      rw [hfp] at ha; dsimp only at ha ⊢; split_ifs at ha ⊢ with hlev hcond hJ h0
      · unfold selectPrimaryOrFail at ha ⊢; dsimp only at ha ⊢; split_ifs at ha ⊢; simp_all
      · cases hch : ctx.childSubdivAt r.T_ext r.yCur r.cellLo r.cellHi (r.rho0 * scheduleTau ctx.D.inp.t (r.level + 1)) (a.2 ⟨r.level, hlev⟩) with
        | none => rw [hch] at ha; simp at ha
        | some p =>
          rw [hch] at ha; dsimp only at ha ⊢; split_ifs at ha ⊢
          exact ih' (advanceChildState ctx r p (scheduleTau ctx.D.inp.t (r.level + 1))) ha

lemma richStepWith_readSet (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (r : RichHeatState ctx) (c : {x // x ∈ ctx.D.extCoords}) (s : Bool) :
    (richStepWith ctx a r c s).readSet = insert c r.readSet ∧
    (∀ x, (richStepWith ctx a r c s).nextPivot = some x → (richStepWith ctx a r c s).status = .active ∧ x ∉ insert c r.readSet) ∧
    ((richStepWith ctx a r c s).status = .active → (richStepWith ctx a r c s).nextPivot.isSome) ∧
    (richStepWith ctx a r c s).yCur = Function.update r.yCur c.1
      (((if s then heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f else -heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f : ℝ) : ℂ)) := by
  set rMid := richStepMid ctx r c s
  have hrMid_read : rMid.readSet = insert c r.readSet := rfl
  have hrMid_y : rMid.yCur = Function.update r.yCur c.1
      (((if s then heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f else -heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f : ℝ) : ℂ)) := rfl
  dsimp only [richStepWith]
  by_cases h1 : (projBranchState ctx r).spatialStopTriggered c s = true
  · rw [ite_eq_left h1]; exact ⟨hrMid_read, fun _ h => by simp [richStepMid] at h, fun h => by simp at h, hrMid_y⟩
  · rw [ite_eq_right h1]
    by_cases h2 : richStepNumFailCond ctx rMid
    · rw [ite_eq_left h2]; exact ⟨hrMid_read, fun _ h => by simp [richStepMid] at h, fun h => by simp at h, hrMid_y⟩
    · rw [ite_eq_right h2]
      cases hpop : popUnreadQueue ctx rMid.readSet rMid.queue with
      | none =>
        dsimp only
        let rBase : RichHeatState ctx := { rMid with status := .active, queue := [], blockRevs := ∅ }
        have hb := advanceLevels_basic ctx a (ctx.J_max - rMid.level) rBase
        exact ⟨hb.1.trans hrMid_read, fun x hx => by have := hb.2.2.2.2.2.2.2.2.2 x hx; exact ⟨this.1, (hb.1.trans hrMid_read) ▸ this.2.1⟩,
          fun ha => advanceLevels_active_nextPivot_isSome ctx a _ rBase ha, hb.2.1.trans hrMid_y⟩
      | some q =>
        rcases q with ⟨⟨xNext, dNext⟩, qRest⟩
        have hp := popUnreadQueue_spec ctx rMid.readSet rMid.queue (xNext, dNext) qRest hpop
        exact ⟨hrMid_read, fun x hx => by simp only [Option.some.injEq] at hx; subst hx; exact ⟨rfl, hrMid_read ▸ hp.1⟩, fun _ => rfl, hrMid_y⟩

lemma richRun_basic (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) :
    ∀ (k : ℕ) (ω : {x // x ∈ ctx.D.extCoords} → Bool),
      let r := richRun ctx a k ω
      (∀ c, r.nextPivot = some c → r.status = .active ∧ c ∉ r.readSet) ∧
      (r.status = .active → r.readSet.card = k ∧ r.nextPivot.isSome) ∧
      (∀ x ∈ r.readSet, r.yCur x.1 = ((if ω x then heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f
        else -heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f : ℝ) : ℂ)) ∧
      (∀ x, x ∉ r.T_ext → r.yCur x = ctx.D.inp.y0 x) := by
  intro k; induction k with
  | zero =>
    intro ω; dsimp only [richRun, richInit]
    cases hcell : ctx.initCells a.1 with
    | none => exact ⟨fun _ h => by simp [deadRichState] at h, fun h => by simp [deadRichState] at h, fun _ h => by simp [deadRichState] at h, fun _ _ => rfl⟩
    | some c =>
      dsimp only; split_ifs with hE
      · set r0 : RichHeatState ctx :=
          { status := .active, readSet := ∅, yCur := ctx.D.inp.y0, initLo := c.1, initHi := c.2.1, rho0 := c.2.2
            E_cur := (c.1 + c.2.1) / 2, cellLo := c.1, cellHi := c.2.1, tau := 1, beta := ctx.D.inp.t ^ (-10 : ℝ),
            level := 0, G_full := (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 ((c.1 + c.2.1) / 2))⁻¹,
            isExtra := false, nextPivot := none, queue := [], blockOrigin := SiteOrd.firstSite ctx.D.inp.B,
            blockRevs := ∅, revCenters := ∅, extraCount := 0, extraRevCount := 0, primCount := 0, primDefectSq := 0,
            histH := fun _ _ => 0, cumScoreInc := fun _ => 0, baseScoreInc := fun _ => 0,
            phiVal := ctx.safeScorePhi ∅ ctx.D.inp.y0 (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 ((c.1 + c.2.1) / 2))⁻¹ (ctx.D.inp.t ^ (-10 : ℝ)) c.2.2,
            exitExcl := none }
        have hb := advanceLevels_basic ctx a ctx.J_max r0
        refine ⟨fun x hx => ⟨(hb.2.2.2.2.2.2.2.2.2 x hx).1, (hb.2.2.2.2.2.2.2.2.2 x hx).2.1⟩,
          fun hact => ⟨by rw [hb.1]; simp [r0], advanceLevels_active_nextPivot_isSome ctx a ctx.J_max r0 hact⟩,
          fun x hx => by rw [hb.1] at hx; exact absurd hx (Finset.notMem_empty _),
          fun x _ => by rw [hb.2.1]⟩
      · exact ⟨fun _ h => by simp [deadRichState] at h, fun h => by simp [deadRichState] at h, fun _ h => by simp [deadRichState] at h, fun _ _ => rfl⟩
  | succ k ih =>
    intro ω
    obtain ⟨hfr, hcard, hy_read, hy_out⟩ := ih ω
    dsimp only [richRun]
    split_ifs with hact
    · cases hnp : (richRun ctx a k ω).nextPivot with
      | none =>
        have := (hcard hact).2; rw [hnp] at this; simp at this
      | some c =>
        dsimp only
        have hcn : c ∉ (richRun ctx a k ω).readSet := (hfr c hnp).2
        have hrs := richStepWith_readSet ctx a (richRun ctx a k ω) c (ω c)
        refine ⟨fun x hx => by have := hrs.2.1 x hx; exact ⟨this.1, hrs.1.symm ▸ this.2⟩,
          fun hact' => ⟨by rw [hrs.1, Finset.card_insert_of_notMem hcn, (hcard hact).1], hrs.2.2.1 hact'⟩, ?_, ?_⟩
        · intro x hx
          rw [hrs.2.2.2]; rw [hrs.1] at hx
          rcases Finset.mem_insert.mp hx with rfl | hrest
          · simp
          · have hne : x.1 ≠ c.1 := fun h => hcn (Subtype.ext h ▸ hrest)
            simp [Function.update, hne, hy_read x hrest]
        · intro x hx
          have hT' : (richStepWith ctx a (richRun ctx a k ω) c (ω c)).T_ext = insert c.1 (richRun ctx a k ω).T_ext := by
            unfold RichHeatState.T_ext; rw [hrs.1, Finset.image_insert]
          rw [hT'] at hx; rw [hrs.2.2.2]
          have hne : x ≠ c.1 := fun h => hx (Finset.mem_insert.mpr (Or.inl h))
          have hnotT : x ∉ (richRun ctx a k ω).T_ext := fun h => hx (Finset.mem_insert.mpr (Or.inr h))
          simp [Function.update, hne, hy_out x hnotT]
    · exact ⟨hfr, fun h => absurd h hact, hy_read, hy_out⟩

lemma richRun_agree_of_readSet (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) :
    ∀ (k : ℕ) (ω ω' : {x // x ∈ ctx.D.extCoords} → Bool),
      (∀ x ∈ (richRun ctx a k ω).readSet, ω' x = ω x) →
      richRun ctx a k ω' = richRun ctx a k ω := by
  intro k; induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro ω ω' hag
    have hsub : (richRun ctx a k ω).readSet ⊆ (richRun ctx a (k + 1) ω).readSet := by
      dsimp only [richRun]; split_ifs with hact
      · cases hnp : (richRun ctx a k ω).nextPivot with
        | none => exact Subset.rfl
        | some c => dsimp only; rw [(richStepWith_readSet ctx a _ c (ω c)).1]; exact Finset.subset_insert _ _
      · exact Subset.rfl
    have heqk : richRun ctx a k ω' = richRun ctx a k ω := ih ω ω' fun x hx => hag x (hsub hx)
    dsimp only [richRun]; rw [heqk]
    split_ifs with hact
    · cases hnp : (richRun ctx a k ω).nextPivot with
      | none => rfl
      | some c =>
        dsimp only
        have hc_mem : c ∈ (richRun ctx a (k + 1) ω).readSet := by
          dsimp only [richRun]; rw [ite_eq_left hact, hnp]; dsimp only
          rw [(richStepWith_readSet ctx a _ c (ω c)).1]; exact Finset.mem_insert_self _ _
        rw [hag c hc_mem]
    · rfl

lemma recoverRich_proj_eq (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (k : ℕ) (ω : {x // x ∈ ctx.D.extCoords} → Bool)
    (hact : (richRun ctx a k ω).status = .active) :
    recoverRich ctx a (projBranchState ctx (richRun ctx a k ω)) = richRun ctx a k ω := by
  have hb := richRun_basic ctx a k ω
  have hcard : (projBranchState ctx (richRun ctx a k ω)).readSet.card = k := (hb.2.1 hact).1
  unfold recoverRich; rw [hcard]
  refine richRun_agree_of_readSet ctx a k ω _ fun x hx => ?_
  have hy := hb.2.2.1 x hx
  have hmag_pos : 0 < heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f := heatTargetMag_pos ctx.hpos
  change decide (0 < ((richRun ctx a k ω).yCur x.1).re) = ω x
  rw [hy]
  cases ω x <;> simp [hmag_pos, not_lt.mpr (neg_nonpos.mpr hmag_pos.le)]

/-- **Concrete Adaptive Heat Process (`AdaptiveHeat.AdaptiveQueryProcess`)** built via
`AdaptiveHeat.mkHeatBranchProcess` for every prescribed branch address `a`. -/
def mkConcreteHeatProc (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) :
    AdaptiveQueryProcess {x // x ∈ ctx.D.extCoords} (HeatBranchState L ctx.D) :=
  open Classical in
  mkHeatBranchProcess ctx.D (projBranchState ctx (richInit ctx a))
    (by
      dsimp only [projBranchState, richInit]
      cases h : ctx.initCells a.1 with
      | none => rfl
      | some c => dsimp only; split_ifs; exact (advanceLevels_basic ctx a ctx.J_max _).1; rfl)
    (fun st =>
      if st.status = .active ∧ projBranchState ctx (recoverRich ctx a st) = st then
        (recoverRich ctx a st).nextPivot
      else none)
    (fun st c hc => by
      split_ifs at hc with h
      have hb := (richRun_basic ctx a st.readSet.card (recoverAns ctx st)).1 c hc
      have hr : (recoverRich ctx a st).readSet = st.readSet := congrArg HeatBranchState.readSet h.2
      exact ⟨h.1, hr ▸ hb.2⟩)
    (fun st c s =>
      let r := recoverRich ctx a st
      if st.status = .active ∧ projBranchState ctx r = st ∧ r.nextPivot = some c then
        (richStepWith ctx a r c s).status
      else .numFail)
    (fun st c s =>
      let r := recoverRich ctx a st
      if st.status = .active ∧ projBranchState ctx r = st ∧ r.nextPivot = some c then
        projBranchState ctx (richStepWith ctx a r c s)
      else { st with readSet := insert c st.readSet })
    (fun st c s => by
      dsimp only; split_ifs with h
      · dsimp only [projBranchState]
        have hr : (recoverRich ctx a st).readSet = st.readSet := congrArg HeatBranchState.readSet h.2.1
        rw [(richStepWith_readSet ctx a _ c s).1, hr]
      · rfl)

/-- Exact simulation identity: `(mkConcreteHeatProc ctx a).run k ω = projBranchState ctx (richRun ctx a k ω)`. -/
theorem concreteProc_run_eq_proj (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) :
    ∀ (k : ℕ) (ω : {x // x ∈ ctx.D.extCoords} → Bool),
      (mkConcreteHeatProc ctx a).run k ω = projBranchState ctx (richRun ctx a k ω) := by
  classical
  intro k; induction k with
  | zero => intro ω; rfl
  | succ k ih =>
    intro ω; dsimp only [AdaptiveQueryProcess.run]; rw [ih ω]
    by_cases hact : (richRun ctx a k ω).status = .active
    · have hrec := recoverRich_proj_eq ctx a k ω hact
      have hnp_some := ((richRun_basic ctx a k ω).2.1 hact).2
      cases hnp : (richRun ctx a k ω).nextPivot with
      | none => rw [hnp] at hnp_some; simp at hnp_some
      | some c =>
        have hnc : (mkConcreteHeatProc ctx a).nextCoord (projBranchState ctx (richRun ctx a k ω)) = some c := by
          dsimp only [mkConcreteHeatProc, mkHeatBranchProcess]
          change (if (richRun ctx a k ω).status = .active then
            if (richRun ctx a k ω).status = .active ∧ projBranchState ctx (recoverRich ctx a (projBranchState ctx (richRun ctx a k ω))) = projBranchState ctx (richRun ctx a k ω)
            then (recoverRich ctx a (projBranchState ctx (richRun ctx a k ω))).nextPivot else none else none) = some c
          rw [ite_eq_left hact, hrec, ite_eq_left ⟨hact, rfl⟩, hnp]
        rw [hnc]
        have hrich : richRun ctx a (k + 1) ω = richStepWith ctx a (richRun ctx a k ω) c (ω c) := by
          dsimp only [richRun]; rw [ite_eq_left hact, hnp]
        rw [hrich]
        dsimp only [mkConcreteHeatProc, mkHeatBranchProcess]
        have hcond : (projBranchState ctx (richRun ctx a k ω)).status = .active ∧
            projBranchState ctx (recoverRich ctx a (projBranchState ctx (richRun ctx a k ω))) = projBranchState ctx (richRun ctx a k ω) ∧
            (recoverRich ctx a (projBranchState ctx (richRun ctx a k ω))).nextPivot = some c :=
          ⟨hact, by rw [hrec], by rw [hrec, hnp]⟩
        rw [ite_eq_left hcond, ite_eq_left hcond, hrec]
        by_cases hsp : (projBranchState ctx (richRun ctx a k ω)).spatialStopTriggered c (ω c) = true
        · have hst : (richStepWith ctx a (richRun ctx a k ω) c (ω c)).status = .spatialFail := by
            dsimp only [richStepWith]; rw [ite_eq_left hsp]
          rw [ite_eq_left hsp]; cases h : projBranchState ctx (richStepWith ctx a (richRun ctx a k ω) c (ω c))
          have hs' : (projBranchState ctx (richStepWith ctx a (richRun ctx a k ω) c (ω c))).status = .spatialFail := hst
          rw [h] at hs'; dsimp only at hs'; subst hs'; rfl
        · rw [ite_eq_right hsp]; rfl
    · have hnc : (mkConcreteHeatProc ctx a).nextCoord (projBranchState ctx (richRun ctx a k ω)) = none := by
        dsimp only [mkConcreteHeatProc, mkHeatBranchProcess]
        change (if (richRun ctx a k ω).status = .active then _ else none) = none
        rw [ite_eq_right hact]
      rw [hnc]; dsimp only [richRun]; rw [ite_eq_right hact]

/-- Exact characterization of `(mkConcreteHeatProc ctx a).nextCoord` on reachable states. -/
lemma concreteProc_nextCoord_eq (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (k : ℕ) (ω : {x // x ∈ ctx.D.extCoords} → Bool) :
    (mkConcreteHeatProc ctx a).nextCoord ((mkConcreteHeatProc ctx a).run k ω) =
      if (richRun ctx a k ω).status = .active then (richRun ctx a k ω).nextPivot else none := by
  classical
  rw [concreteProc_run_eq_proj]
  by_cases hact : (richRun ctx a k ω).status = .active
  · have hrec := recoverRich_proj_eq ctx a k ω hact
    rw [ite_eq_left hact]; dsimp only [mkConcreteHeatProc, mkHeatBranchProcess]
    change (if (richRun ctx a k ω).status = .active then
      if (richRun ctx a k ω).status = .active ∧ projBranchState ctx (recoverRich ctx a (projBranchState ctx (richRun ctx a k ω))) = projBranchState ctx (richRun ctx a k ω)
      then (recoverRich ctx a (projBranchState ctx (richRun ctx a k ω))).nextPivot else none else none) = _
    rw [ite_eq_left hact, hrec, ite_eq_left ⟨hact, rfl⟩]
  · rw [ite_eq_right hact]; dsimp only [mkConcreteHeatProc, mkHeatBranchProcess]
    change (if (richRun ctx a k ω).status = .active then _ else none) = none
    rw [ite_eq_right hact]

/-- Core pathwise invariant maintained by `RichHeatState` at every step `k`. -/
structure RichInvariant (r : RichHeatState ctx) : Prop where
  hinit_cell : r.status ≠ .deadBranch → ∃ idx : Fin ctx.M_init, ctx.initCells idx = some (r.initLo, r.initHi, r.rho0)
  hcell_sub : r.status ≠ .deadBranch → r.initLo ≤ r.cellLo ∧ r.cellLo ≤ r.cellHi ∧ r.cellHi ≤ r.initHi ∧
    r.E_cur ∈ Set.Ioo ctx.D.E_lo ctx.D.E_hi ∧ r.E_cur ∈ Set.Icc r.cellLo r.cellHi
  hcell_len : r.status ≠ .deadBranch → r.cellHi - r.cellLo ≤ r.rho0 * scheduleTau ctx.D.inp.t r.level
  hlev_lt : r.level < ctx.J_max
  hparams : 0 < r.rho0 ∧ r.rho0 ≤ 1 ∧ 0 ≤ r.beta ∧ 0 < r.tau ∧
    scheduleTau ctx.D.inp.t (r.level + 1) ≤ r.tau ∧ r.tau ≤ scheduleTau ctx.D.inp.t r.level
  hT_sub : r.T_ext ⊆ ctx.D.extCoords
  hT_card : (r.T_ext.card : ℝ) ≤ ctx.D.inp.t ^ (-(1 + ehPar))
  hT_loc : ∀ x ∈ r.T_ext, ∃ b ∈ ctx.D.inp.B, (torusL1Dist L x b : ℝ) ≤ ctx.D.inp.t ^ (-4 : ℝ)
  hy_out : ∀ x, x ∉ r.T_ext → r.yCur x = ctx.D.inp.y0 x
  hy_T : ∀ x ∈ r.T_ext, ‖r.yCur x‖ ≤ ctx.D.C_in ∧ (r.yCur x).im = 0
  hinv : r.status ≠ .deadBranch →
    cutSchrodingerMat L ctx.D.inp.Q r.yCur r.E_cur * r.G_full = 1 ∧
    r.G_full * cutSchrodingerMat L ctx.D.inp.Q r.yCur r.E_cur = 1 ∧
    r.G_fullᵀ = r.G_full
  hG_op : r.status = .active ∨ r.status = .completed → OpNormLe r.G_full (ctx.D.inp.t ^ (5500 : ℕ) / r.rho0)
  hP1 : r.status = .active ∨ r.status = .completed →
    ∀ i j : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ heatNearSet ctx.D.inp → j.1 ∈ heatNearSet ctx.D.inp →
      (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * ‖r.G_full i j‖ ≤ 2 * ctx.D.inp.A_bound
  hP2 : r.status = .active ∨ r.status = .completed →
    ∀ i : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ heatNearSet ctx.D.inp →
      lpNorm4 (r.frozenRow ctx i) ≤ 2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4)
  hP4 : r.status = .active ∨ r.status = .completed →
    ∀ i : {w // w ∈ ctx.D.inp.Q}, ctx.safeRowScore r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau) i ≤ 8 * ctx.l
  hP4_comp : r.status = .completed →
    r.beta = 0 ∧ (∀ i : {w // w ∈ ctx.D.inp.Q}, ctx.safeRowScore r.T_ext r.yCur r.G_full 0 (r.rho0 * r.tau) i ≤ 9 / 4 * ctx.l)
  hcomp_exit : r.status = .completed →
    (r.exitExcl = none ∧ r.level + 1 = ctx.J_max ∧ r.tau = scheduleTau ctx.D.inp.t ctx.J_max) ∨
    (r.level + 1 < ctx.J_max ∧ r.tau = scheduleTau ctx.D.inp.t (r.level + 1) ∧
      r.exitExcl = some (ctx.childSubdivAt r.T_ext r.yCur r.cellLo r.cellHi (r.rho0 * r.tau)))
  hpiv_loc : r.status = .active → ∀ c, r.nextPivot = some c →
    (∃ b ∈ ctx.D.inp.B, (torusL1Dist L c.1 b : ℝ) ≤ ctx.D.inp.t ^ (-4 : ℝ)) ∧
    (r.isExtra = false →
      r.blockOrigin = c.1 ∧ r.queue = [] ∧ r.blockRevs = ∅ ∧
      (∃ b ∈ ctx.D.inp.B, (torusL1Dist L c.1 b : ℝ) ≤ (1 / 2 : ℝ) * ctx.D.inp.t ^ (-4 : ℝ)) ∧
      2 * ctx.l ≤ ctx.safeRowScore r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau) (extInQ ctx.D c) ∧
      r.primDefectSq + ‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1) (r.G_full (extInQ ctx.D c) (extInQ ctx.D c))‖ ^ 2 ≤
        ctx.D.inp.t ^ (-1 + (26 / 100 : ℝ) * deltaPar)) ∧
    (r.isExtra = true → ∃ d, (c, d) :: r.queue.tail = r.queue ∧ d ≤ r.blockRevs.card)
  hblock : r.status = .active →
    r.blockRevs ⊆ r.revCenters ∧ r.blockRevs.card ≤ ctx.D.inp.B0 ∧
    (∀ w ∈ r.blockRevs, (torusL1Dist L w.1 r.blockOrigin : ℝ) ≤ (r.blockRevs.card : ℝ) * (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ)) ∧
    (r.blockRevs.Nonempty ∨ r.queue ≠ [] →
      r.blockOrigin ∈ ctx.D.inp.Q ∧ ∃ b ∈ ctx.D.inp.B, (torusL1Dist L r.blockOrigin b : ℝ) ≤ (1 / 2 : ℝ) * ctx.D.inp.t ^ (-4 : ℝ))
  hq_loc : r.status = .active → ∀ e ∈ r.queue,
    e.2 ≤ r.blockRevs.card ∧ (∃ b ∈ ctx.D.inp.B, (torusL1Dist L e.1.1 b : ℝ) ≤ ctx.D.inp.t ^ (-4 : ℝ)) ∧
    (torusL1Dist L e.1.1 r.blockOrigin : ℝ) ≤ (e.2 : ℝ) * (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ)
  hcnts : r.status = .active → r.readSet.card < ctx.N ∧
    (ctx.D.inp.t ^ aPar < ctx.D.inp.lam →
      (r.revCenters.card : ℝ) < ctx.D.inp.t ^ (-(4 / 1000 : ℝ)) ∧
      (r.extraCount : ℝ) < ctx.D.inp.t ^ (-(5 / 1000 : ℝ)) ∧
      (r.extraRevCount : ℝ) < ctx.D.inp.t ^ (-(1 / (10 : ℝ) ^ 9))) ∧
    (¬ (ctx.D.inp.t ^ aPar < ctx.D.inp.lam) → r.extraCount = 0 ∧ r.isExtra = false)
  hphi_lo : -(10 * ctx.l * ctx.D.inp.t ^ (-nuPar)) ≤ r.phiVal
  hphi_hi : r.phiVal ≤ ctx.D.inp.t ^ (-nuPar)
  hphi_eq : r.status = .active ∨ r.status = .completed →
    r.phiVal = ctx.safeScorePhi r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau)
  hrev_sub : r.revCenters ⊆ r.readSet
  hprim_def_nn : 0 ≤ r.primDefectSq

/-- Helper: `yCur` damping and realness properties from `RichInvariant`. -/
lemma RichInvariant.y_props {r : RichHeatState ctx} (hr : RichInvariant ctx r) :
    (∀ x ∈ ctx.D.inp.Q, ‖r.yCur x‖ ≤ ctx.D.C_in) ∧
    (∀ x ∈ ctx.D.inp.Q, x ∉ ctx.D.inp.A0 \ r.T_ext → (r.yCur x).im = 0) ∧
    (∀ x ∈ ctx.D.inp.A0 \ r.T_ext, ctx.D.c_D * ctx.D.inp.t ≤ -(r.yCur x).im ∧ -(r.yCur x).im ≤ ctx.D.C_in * ctx.D.inp.t) := by
  refine ⟨fun x hxQ => ?_, fun x hxQ hx => ?_, fun x hx => ?_⟩
  · by_cases hxT : x ∈ r.T_ext
    · exact (hr.hy_T x hxT).1
    · rw [hr.hy_out x hxT]; exact ctx.D.hy0_bd x hxQ
  · by_cases hxT : x ∈ r.T_ext
    · exact (hr.hy_T x hxT).2
    · rw [hr.hy_out x hxT]; exact ctx.D.hreal_T0 x hxQ fun hA => hx (Finset.mem_sdiff.mpr ⟨hA, hxT⟩)
  · rw [hr.hy_out x (Finset.mem_sdiff.mp hx).2]; exact ctx.D.hdamp_A0 x (Finset.mem_sdiff.mp hx).1

/-- Helper: `ySharpOf r.yCur` bounds for `childSubdivAt_spec`. -/
lemma RichInvariant.ySharp_props {r : RichHeatState ctx} (hr : RichInvariant ctx r) :
    (∀ x ∈ ctx.D.inp.Q, ‖ctx.ySharpOf r.yCur x‖ ≤ ctx.D.C_in) ∧
    (∀ x ∈ ctx.D.inp.Q, x ∉ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext) → (ctx.ySharpOf r.yCur x).im = 0) ∧
    (∀ x ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext), ctx.D.c_D * ctx.D.inp.t ≤ -(ctx.ySharpOf r.yCur x).im) := by
  have hy := hr.y_props ctx
  refine ⟨fun x hxQ => ?_, fun x hxQ hx => ?_, fun x hx => ?_⟩
  · unfold HeatExecCtx.ySharpOf; split_ifs with hB
    · simpa [Complex.norm_real] using ctx.D.hcore_bd x hB
    · exact hy.1 x hxQ
  · unfold HeatExecCtx.ySharpOf; split_ifs with hB
    · simp
    · exact hy.2.1 x hxQ fun hA => hx (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hA).1,
        fun hu => (Finset.mem_union.mp hu).elim hB (Finset.mem_sdiff.mp hA).2⟩)
  · have hxB : x ∉ ctx.D.inp.B := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ h)
    have hxT : x ∉ r.T_ext := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ h)
    unfold HeatExecCtx.ySharpOf; rw [ite_eq_right hxB]
    exact (hy.2.2 x (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hxT⟩)).1

/-- Helper: `regMat` is positive definite for any non-dead state obeying `RichInvariant`. -/
lemma RichInvariant.regMat_posDef {r : RichHeatState ctx} (hr : RichInvariant ctx r)
    (hnd : r.status ≠ .deadBranch) :
    (regMat (cutBoxX ctx.D.inp.Q r.yCur (qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext)))
      (qFilter ctx.D.inp.Q ctx.D.inp.B) r.G_full)
      (weightedGreenCol (cutBoxD ctx.D.inp.Q r.yCur) (qFilter ctx.D.inp.Q ctx.D.inp.B) r.G_full)
      r.beta (r.rho0 * r.tau)).PosDef := by
  have hy := hr.y_props ctx
  exact regMat_posDef_cutBox ctx.D r.T_ext r.yCur r.E_cur r.G_full (hr.hinv hnd).1
    (fun b hb => lt_of_lt_of_le (mul_pos ctx.D.hcD_pos ctx.D.inp.ht_pos)
      (hy.2.2 b (Finset.mem_sdiff.mpr ⟨ctx.D.inp.hB_sub_A0 hb, fun hT => (Finset.mem_sdiff.mp (hr.hT_sub hT)).2 hb⟩)).1)
    hr.hparams.2.2.1 (mul_pos hr.hparams.1 hr.hparams.2.2.2.1)

/-- Helper: unread column `ℓ⁴` bound directly from frozen-row `(P2_fr)` and symmetry `Gᵀ = G`. -/
lemma RichInvariant.col_l4_le {r : RichHeatState ctx} (hr : RichInvariant ctx r)
    (hact : r.status = .active) (c : {w // w ∈ ctx.D.extCoords}) :
    Real.sqrt (∑ i : {w // w ∈ ctx.D.inp.Q}, ‖r.hCur ctx i (extInQ ctx.D c)‖ ^ 4) ≤
      (2 * ctx.D.inp.A_bound) ^ 2 * Real.sqrt (ctx.D.inp.t ^ (1 + deltaPar)) := by
  have hGT := (hr.hinv (by rw [hact]; decide)).2.2
  have hP2 := hr.hP2 (Or.inl hact) (extInQ ctx.D c) (Finset.mem_sdiff.mp c.2).1
  have hpt : ∀ i : {w // w ∈ ctx.D.inp.Q}, ‖r.hCur ctx i (extInQ ctx.D c)‖ ≤ ‖r.frozenRow ctx (extInQ ctx.D c) i‖ := fun i => by
    have hsym : r.hCur ctx i (extInQ ctx.D c) = r.hCur ctx (extInQ ctx.D c) i := by
      simp only [RichHeatState.hCur, maskActive, Matrix.smul_apply, smul_eq_mul, and_comm]
      split_ifs
      · have hsymG : r.G_full i (extInQ ctx.D c) = r.G_full (extInQ ctx.D c) i :=
          congrFun (congrFun hGT (extInQ ctx.D c)) i
        rw [hsymG]
      · rfl
    have hle_live : ‖r.hCur ctx (extInQ ctx.D c) i‖ ≤ ‖r.liveRow ctx (extInQ ctx.D c) i‖ := by
      simp only [RichHeatState.hCur, RichHeatState.liveRow, maskActive, Matrix.smul_apply, smul_eq_mul]
      by_cases hiA : i.1 ∈ ctx.D.inp.A0 \ r.T_ext
      · by_cases hcA : (extInQ ctx.D c).1 ∈ ctx.D.inp.A0 \ r.T_ext
        · simp [hcA, hiA]
        · simp [hcA, hiA]; positivity
      · simp [hiA]
    rw [hsym]; unfold RichHeatState.frozenRow
    by_cases hiE : i.1 ∈ ctx.D.extCoords
    · rw [dite_eq_left hiE]; by_cases hiR : ⟨i.1, hiE⟩ ∈ r.readSet
      · rw [ite_eq_left hiR]
        have hiT : i.1 ∈ r.T_ext := Finset.mem_image.mpr ⟨⟨i.1, hiE⟩, hiR, rfl⟩
        have hzero : r.hCur ctx (extInQ ctx.D c) i = 0 := by
          simp [RichHeatState.hCur, maskActive, hiT]
        rw [hzero, norm_zero]; exact norm_nonneg _
      · rw [ite_eq_right hiR]; exact hle_live
    · rw [dite_eq_right hiE]; exact hle_live
  have hsum_le : ∑ i : {w // w ∈ ctx.D.inp.Q}, ‖r.hCur ctx i (extInQ ctx.D c)‖ ^ 4 ≤
      ((2 * ctx.D.inp.A_bound) ^ 2 * Real.sqrt (ctx.D.inp.t ^ (1 + deltaPar))) ^ 2 := by
    have h4 : (lpNorm4 (r.frozenRow ctx (extInQ ctx.D c))) ^ 4 ≤
        (2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4)) ^ 4 :=
      pow_le_pow_left₀ (lpNorm4_nonneg _) hP2 4
    have hlhs : (lpNorm4 (r.frozenRow ctx (extInQ ctx.D c))) ^ 4 =
        ∑ i : {w // w ∈ ctx.D.inp.Q}, ‖r.frozenRow ctx (extInQ ctx.D c) i‖ ^ 4 := by
      unfold lpNorm4
      calc (Real.sqrt (Real.sqrt (∑ i, ‖r.frozenRow ctx (extInQ ctx.D c) i‖ ^ 4))) ^ 4
          = ((Real.sqrt (Real.sqrt (∑ i, ‖r.frozenRow ctx (extInQ ctx.D c) i‖ ^ 4))) ^ 2) ^ 2 := by ring
        _ = ∑ i, ‖r.frozenRow ctx (extInQ ctx.D c) i‖ ^ 4 := by
            rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
    have hrhs : (2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4)) ^ 4 =
        ((2 * ctx.D.inp.A_bound) ^ 2 * Real.sqrt (ctx.D.inp.t ^ (1 + deltaPar))) ^ 2 := by
      have hH : (ctx.H_val ^ ((1 : ℝ) / 4)) ^ 4 = ctx.D.inp.t ^ (1 + deltaPar) := by
        unfold HeatExecCtx.H_val
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg ctx.D.inp.ht_pos.le _)]
        norm_num
      rw [mul_pow, hH]; symm
      rw [mul_pow, Real.sq_sqrt (Real.rpow_nonneg ctx.D.inp.ht_pos.le (1 + deltaPar))]; ring
    rw [hlhs, hrhs] at h4
    exact (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hpt i) 4).trans h4
  exact (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq (by have := ctx.D.inp.hA_ge1; positivity))

/-- Without a high unread site all scores are at most `2 l / κ`. -/
lemma RichInvariant.score_le_of_highAt_none {r : RichHeatState ctx} (hr : RichInvariant ctx r)
    (hnd : r.status ≠ .deadBranch) {β τ : ℝ} (hβ : 0 ≤ β) (hτ : 0 < τ) (hfp : highAt ctx r β τ = none)
    (i : {w // w ∈ ctx.D.inp.Q}) :
    ctx.safeRowScore r.T_ext r.yCur r.G_full β (r.rho0 * τ) i ≤ 2 * ctx.l / ctx.D.inp.κ.val := by
  have hl : 0 < ctx.l := Real.rpow_pos_of_pos ctx.D.inp.ht_pos _
  have hy := hr.y_props ctx
  have hM0 := regMat_posDef_cutBox ctx.D r.T_ext r.yCur r.E_cur r.G_full (hr.hinv hnd).1
    (fun b hb => lt_of_lt_of_le (mul_pos ctx.D.hcD_pos ctx.D.inp.ht_pos)
      (hy.2.2 b (Finset.mem_sdiff.mpr ⟨ctx.D.inp.hB_sub_A0 hb, fun hT => (Finset.mem_sdiff.mp (hr.hT_sub hT)).2 hb⟩)).1)
    hβ (mul_pos hr.hparams.1 hτ)
  by_contra hgt; push Not at hgt
  by_cases hi : i ∈ qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext))
  · have hsc := hgt
    unfold HeatExecCtx.safeRowScore at hsc; dsimp only at hsc
    rw [dite_eq_left hM0, dite_eq_left hi] at hsc
    obtain ⟨b, hbB, hdist⟩ := ctx.hloc_score r.T_ext (hr.hT_sub.trans (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Subset.rfl))
      hr.hT_card r.yCur r.E_cur r.G_full hβ (mul_pos hr.hparams.1 hτ).le
      hy.2.1 hy.2.2 (hr.hinv hnd).1 (hr.hinv hnd).2.1 hM0 ⟨i, hi⟩ ((two_l_le ctx).trans hsc.le)
    have hiR := (Finset.mem_filter.mp hi).2
    have hiK : i.1 ∈ heatNearSet ctx.D.inp := Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hiR).1, b, hbB, by linarith [Real.rpow_pos_of_pos ctx.D.inp.ht_pos (-4 : ℝ)]⟩
    have hi_ext : i.1 ∈ ctx.D.extCoords := Finset.mem_sdiff.mpr
      ⟨hiK, fun hB => (Finset.mem_sdiff.mp hiR).2 (Finset.mem_union_left _ hB)⟩
    have hx_not : (⟨i.1, hi_ext⟩ : {w // w ∈ ctx.D.extCoords}) ∉ r.readSet := fun hmem =>
      (Finset.mem_sdiff.mp hiR).2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hmem, rfl⟩))
    exact absurd hgt (not_lt.mpr (highAt_none ctx hfp ⟨i.1, hi_ext⟩ hx_not).le)
  · unfold HeatExecCtx.safeRowScore at hgt; dsimp only at hgt
    rw [dite_eq_left hM0, dite_eq_right hi] at hgt
    exact absurd hgt (not_lt.mpr (div_nonneg (by positivity) ctx.D.inp.κ.pos.le))

/-- One grid step raises a score at most by the factor `20/19`. -/
lemma RichInvariant.score_ratio {r : RichHeatState ctx} (hr : RichInvariant ctx r)
    (hnd : r.status ≠ .deadBranch) {β₁ β₂ τ₁ τ₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hb : 19 / 20 * β₂ ≤ β₁) (ht : 19 / 20 * τ₂ ≤ τ₁) (i : {w // w ∈ ctx.D.inp.Q}) :
    ctx.safeRowScore r.T_ext r.yCur r.G_full β₁ (r.rho0 * τ₁) i ≤
      ctx.safeRowScore r.T_ext r.yCur r.G_full β₂ (r.rho0 * τ₂) i / (19 / 20) := by
  have hy := hr.y_props ctx
  have hBd : ∀ b ∈ ctx.D.inp.B, 0 < -(r.yCur b).im := fun b hb =>
    lt_of_lt_of_le (mul_pos ctx.D.hcD_pos ctx.D.inp.ht_pos)
      (hy.2.2 b (Finset.mem_sdiff.mpr ⟨ctx.D.inp.hB_sub_A0 hb, fun hT => (Finset.mem_sdiff.mp (hr.hT_sub hT)).2 hb⟩)).1
  have hM₁ := regMat_posDef_cutBox ctx.D r.T_ext r.yCur r.E_cur r.G_full (hr.hinv hnd).1 hBd hβ₁ (mul_pos hr.hparams.1 hτ₁)
  have hM₂ := regMat_posDef_cutBox ctx.D r.T_ext r.yCur r.E_cur r.G_full (hr.hinv hnd).1 hBd hβ₂ (mul_pos hr.hparams.1 hτ₂)
  unfold HeatExecCtx.safeRowScore; dsimp only
  rw [dite_eq_left hM₁, dite_eq_left hM₂]
  split_ifs with hi
  · refine rowScore_le_div _ _ (by norm_num) (by norm_num) hb ?_ hM₁ hM₂ ⟨i, hi⟩
    calc 19 / 20 * (r.rho0 * τ₂) = r.rho0 * (19 / 20 * τ₂) := by ring
      _ ≤ r.rho0 * τ₁ := mul_le_mul_of_nonneg_left ht hr.hparams.1.le
  · simp

/-- Limit of the grid at `β = 0`. -/
lemma RichInvariant.score_zero_le {r : RichHeatState ctx} (hr : RichInvariant ctx r)
    (hnd : r.status ≠ .deadBranch) {β τ C : ℝ} (hβ : 0 ≤ β) (hτ : 0 < τ) (i : {w // w ∈ ctx.D.inp.Q})
    (h : ∀ k : ℕ, ctx.safeRowScore r.T_ext r.yCur r.G_full ((19 / 20 : ℝ) ^ k * β) (r.rho0 * τ) i ≤ C) :
    ctx.safeRowScore r.T_ext r.yCur r.G_full 0 (r.rho0 * τ) i ≤ C := by
  have hy := hr.y_props ctx
  have hBd : ∀ b ∈ ctx.D.inp.B, 0 < -(r.yCur b).im := fun b hb =>
    lt_of_lt_of_le (mul_pos ctx.D.hcD_pos ctx.D.inp.ht_pos)
      (hy.2.2 b (Finset.mem_sdiff.mpr ⟨ctx.D.inp.hB_sub_A0 hb, fun hT => (Finset.mem_sdiff.mp (hr.hT_sub hT)).2 hb⟩)).1
  have hM : ∀ s ∈ Set.Ici (0 : ℝ), _ := fun s hs =>
    regMat_posDef_cutBox ctx.D r.T_ext r.yCur r.E_cur r.G_full (hr.hinv hnd).1 hBd
      (mul_nonneg (Set.mem_Ici.mp hs) hβ) (mul_pos hr.hparams.1 hτ)
  have hpow : ∀ k : ℕ, (19 / 20 : ℝ) ^ k ∈ Set.Ici (0 : ℝ) := fun k => Set.mem_Ici.mpr (by positivity)
  have hz : ctx.safeRowScore r.T_ext r.yCur r.G_full 0 (r.rho0 * τ) i =
      ctx.safeRowScore r.T_ext r.yCur r.G_full (0 * β) (r.rho0 * τ) i := by rw [zero_mul]
  rw [hz]
  by_cases hi : i ∈ qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext))
  · have key : ∀ s (hs : s ∈ Set.Ici (0 : ℝ)), ctx.safeRowScore r.T_ext r.yCur r.G_full (s * β) (r.rho0 * τ) i =
        rowScore _ _ (s * β) (r.rho0 * τ) (hM s hs) ⟨i, hi⟩ := fun s hs => by
      unfold HeatExecCtx.safeRowScore; dsimp only; rw [dite_eq_left (hM s hs), dite_eq_left hi]
    have hcont := rowScore_continuousOn_curve _ _ (Set.Ici (0 : ℝ)) (fun s => s * β) (fun _ => r.rho0 * τ)
      (continuousOn_id.mul continuousOn_const) continuousOn_const hM ⟨i, hi⟩
    have hlim := (hcont 0 (Set.mem_Ici.mpr le_rfl)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (r := (19 / 20 : ℝ)) (by norm_num) (by norm_num),
        Filter.Eventually.of_forall hpow⟩)
    have e : ∀ s (hs : s ∈ Set.Ici (0 : ℝ)), _ := fun s hs =>
      rowScore_eq_inv_diag_re _ _ (mul_nonneg (Set.mem_Ici.mp hs) hβ) (mul_pos hr.hparams.1 hτ).le (hM s hs) ⟨i, hi⟩
    rw [key 0 (Set.mem_Ici.mpr le_rfl), e 0 (Set.mem_Ici.mpr le_rfl)]
    refine le_of_tendsto hlim (Filter.Eventually.of_forall fun k => ?_)
    have h1 := h k
    rw [key _ (hpow k), e _ (hpow k)] at h1
    exact h1
  · have h1 := h 0
    unfold HeatExecCtx.safeRowScore at h1 ⊢; dsimp only at h1 ⊢
    rw [dite_eq_left (hM _ (hpow 0)), dite_eq_right hi] at h1
    rw [dite_eq_left (hM 0 (Set.mem_Ici.mpr le_rfl)), dite_eq_right hi]; exact h1

/-- The potential does not increase when the parameters shrink and the new scores are at most `9/4 l`. -/
lemma RichInvariant.phi_le {r : RichHeatState ctx} (hr : RichInvariant ctx r) (hact : r.status = .active)
    {β τ : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ r.beta) (hτ : 0 < τ) (hτ' : τ ≤ r.tau)
    (h : ∀ i, ctx.safeRowScore r.T_ext r.yCur r.G_full β (r.rho0 * τ) i ≤ 9 / 4 * ctx.l) :
    ctx.safeScorePhi r.T_ext r.yCur r.G_full β (r.rho0 * τ) ≤ r.phiVal := by
  have hnd : r.status ≠ .deadBranch := by rw [hact]; decide
  have hl : 0 < ctx.l := Real.rpow_pos_of_pos ctx.D.inp.ht_pos _
  have hy := hr.y_props ctx
  have hBd : ∀ b ∈ ctx.D.inp.B, 0 < -(r.yCur b).im := fun b hb =>
    lt_of_lt_of_le (mul_pos ctx.D.hcD_pos ctx.D.inp.ht_pos)
      (hy.2.2 b (Finset.mem_sdiff.mpr ⟨ctx.D.inp.hB_sub_A0 hb, fun hT => (Finset.mem_sdiff.mp (hr.hT_sub hT)).2 hb⟩)).1
  have hM := regMat_posDef_cutBox ctx.D r.T_ext r.yCur r.E_cur r.G_full (hr.hinv hnd).1 hBd hβ (mul_pos hr.hparams.1 hτ)
  have hM0 := hr.regMat_posDef ctx hnd
  rw [hr.hphi_eq (Or.inl hact)]
  unfold HeatExecCtx.safeScorePhi; dsimp only
  rw [dite_eq_left hM, dite_eq_left hM0]
  refine (scorePotential_basic_props _ _ (r_star := 0) hl.le).2.2 fun i =>
    ⟨(rowScore_basic_bounds _ _ hr.hparams.2.2.1 (mul_pos hr.hparams.1 hr.hparams.2.2.2.1).le hM0).1 i,
      rowScore_antitone_params _ _ hβ' (mul_le_mul_of_nonneg_left hτ' hr.hparams.1.le) hM hM0 i, ?_⟩
  have h1 := h i.1
  unfold HeatExecCtx.safeRowScore at h1; dsimp only at h1
  rw [dite_eq_left hM, dite_eq_left i.2] at h1
  linarith only [h1, hl]

private lemma cap_num {kf : Factor} {x l : ℝ} (hl : 0 < l) (h : x ≤ 2 * l / kf.val) : x / (19 / 20) ≤ 9 / 4 * l := by
  have h1 : 2 * l / kf.val ≤ 32 / 15 * l := by
    rw [div_le_iff₀ kf.pos]; nlinarith only [mul_le_mul_of_nonneg_left kf.lo hl.le]
  rw [div_le_iff₀ (by norm_num)]; linarith only [h, h1, hl]

private lemma cap_num' {kf : Factor} {x l : ℝ} (hl : 0 < l) (h : x ≤ 2 * l / kf.val) : x ≤ 9 / 4 * l := by
  have h1 : 2 * l / kf.val ≤ 32 / 15 * l := by
    rw [div_le_iff₀ kf.pos]; nlinarith only [mul_le_mul_of_nonneg_left kf.lo hl.le]
  linarith only [h, h1, hl]

/-- What a ridge found on the grid satisfies. -/
lemma RichInvariant.ridge_spec {r : RichHeatState ctx} (hr : RichInvariant ctx r) (hact : r.status = .active)
    (hfp : findHighScorePivot ctx r = none) {τn : ℝ} (hτn : 0 < τn) (hτle : τn ≤ r.tau)
    (h : (ridgePick ctx r τn).isSome) :
    0 ≤ ((ridgePick ctx r τn).get h).1 ∧ ((ridgePick ctx r τn).get h).1 ≤ r.beta ∧
    τn ≤ ((ridgePick ctx r τn).get h).2.1 ∧ ((ridgePick ctx r τn).get h).2.1 ≤ r.tau ∧
    ((ridgePick ctx r τn).get h).2.2 ∉ r.readSet ∧
    (∀ i, ctx.safeRowScore r.T_ext r.yCur r.G_full ((ridgePick ctx r τn).get h).1
      (r.rho0 * ((ridgePick ctx r τn).get h).2.1) i ≤ 9 / 4 * ctx.l) ∧
    2 * ctx.l ≤ ctx.safeRowScore r.T_ext r.yCur r.G_full ((ridgePick ctx r τn).get h).1
      (r.rho0 * ((ridgePick ctx r τn).get h).2.1) (extInQ ctx.D ((ridgePick ctx r τn).get h).2.2) ∧
    ctx.safeScorePhi r.T_ext r.yCur r.G_full ((ridgePick ctx r τn).get h).1
      (r.rho0 * ((ridgePick ctx r τn).get h).2.1) ≤ r.phiVal := by
  have hnd : r.status ≠ .deadBranch := by rw [hact]; decide
  have hl : 0 < ctx.l := Real.rpow_pos_of_pos ctx.D.inp.ht_pos _
  have hβ0 := hr.hparams.2.2.1
  have hτ0 := hr.hparams.2.2.2.1
  have hx := highAt_some ctx (ridgePick_high ctx h)
  have hp1 : ∀ k : ℕ, (19 / 20 : ℝ) ^ k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have hp0 : ∀ k : ℕ, 0 < (19 / 20 : ℝ) ^ k := fun k => by positivity
  suffices hs : 0 ≤ ((ridgePick ctx r τn).get h).1 ∧ ((ridgePick ctx r τn).get h).1 ≤ r.beta ∧
      τn ≤ ((ridgePick ctx r τn).get h).2.1 ∧ ((ridgePick ctx r τn).get h).2.1 ≤ r.tau ∧
      ∀ i, ctx.safeRowScore r.T_ext r.yCur r.G_full ((ridgePick ctx r τn).get h).1
        (r.rho0 * ((ridgePick ctx r τn).get h).2.1) i ≤ 9 / 4 * ctx.l by
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hx.1, hs.2.2.2.2, hx.2,
      hr.phi_le ctx hact hs.1 hs.2.1 (hτn.trans_le hs.2.2.1) hs.2.2.2.1 hs.2.2.2.2⟩
  rcases ridgeOf_cases (highAt ctx r) r.beta r.tau τn with ⟨p, hp, _, hc⟩ | ⟨hn, _⟩
  · have e : (ridgePick ctx r τn).get h = p := Option.get_of_eq_some h hp
    rw [e]
    rcases hc with ⟨k, h1, h2, hk⟩ | ⟨hno, j, h1, h2, hj⟩
    · rw [h1, h2]
      refine ⟨mul_nonneg (hp0 k).le hβ0, mul_le_of_le_one_left hβ0 (hp1 k), hτle, le_rfl, fun i => ?_⟩
      cases k with
      | zero =>
        rw [pow_zero, one_mul]
        exact cap_num' hl (hr.score_le_of_highAt_none ctx hnd hβ0 hτ0 hfp i)
      | succ m =>
        refine (hr.score_ratio ctx hnd (mul_nonneg (hp0 _).le hβ0) (mul_nonneg (hp0 m).le hβ0) hτ0 hτ0
          (by rw [pow_succ]; linarith only) (by linarith only [hτ0]) i).trans ?_
        exact cap_num hl (hr.score_le_of_highAt_none ctx hnd (mul_nonneg (hp0 m).le hβ0) hτ0 (hk m m.lt_succ_self) i)
    · rw [h1, h2]
      have hmaxle : max ((19 / 20 : ℝ) ^ j * r.tau) τn ≤ r.tau := max_le (mul_le_of_le_one_left hτ0.le (hp1 j)) hτle
      refine ⟨le_rfl, hβ0, le_max_right _ _, hmaxle, fun i => ?_⟩
      cases j with
      | zero =>
        rw [pow_zero, one_mul, max_eq_left hτle]
        exact cap_num' hl (hr.score_zero_le ctx hnd hβ0 hτ0 i fun k =>
          hr.score_le_of_highAt_none ctx hnd (mul_nonneg (hp0 k).le hβ0) hτ0 (hno k) i)
      | succ m =>
        have hm0 : 0 < max ((19 / 20 : ℝ) ^ m * r.tau) τn := hτn.trans_le (le_max_right _ _)
        refine (hr.score_ratio ctx hnd le_rfl le_rfl (hτn.trans_le (le_max_right _ _)) hm0
          (by norm_num) ?_ i).trans (cap_num hl (hr.score_le_of_highAt_none ctx hnd le_rfl hm0 (hj m m.lt_succ_self) i))
        rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 19 / 20)]
        exact max_le_max (by rw [pow_succ]; linarith only) (by linarith only [hτn])
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
    exact absurd (hn.symm.trans hp) (by simp)

/-- If the grid finds nothing, the checkpoint has scores at most `9/4 l` and no larger potential. -/
lemma RichInvariant.ridge_none {r : RichHeatState ctx} (hr : RichInvariant ctx r) (hact : r.status = .active)
    {τn : ℝ} (hτn : 0 < τn) (hτle : τn ≤ r.tau) (h : ¬ (ridgePick ctx r τn).isSome) :
    (∀ i, ctx.safeRowScore r.T_ext r.yCur r.G_full 0 (r.rho0 * τn) i ≤ 9 / 4 * ctx.l) ∧
      ctx.safeScorePhi r.T_ext r.yCur r.G_full 0 (r.rho0 * τn) ≤ r.phiVal := by
  have hnd : r.status ≠ .deadBranch := by rw [hact]; decide
  have hl : 0 < ctx.l := Real.rpow_pos_of_pos ctx.D.inp.ht_pos _
  have hτ0 := hr.hparams.2.2.2.1
  have hs : ∀ i, ctx.safeRowScore r.T_ext r.yCur r.G_full 0 (r.rho0 * τn) i ≤ 9 / 4 * ctx.l := by
    rcases ridgeOf_cases (highAt ctx r) r.beta r.tau τn with ⟨p, hp, _⟩ | ⟨_, _, hj⟩
    · exact absurd (Option.isSome_iff_exists.mpr ⟨p, hp⟩) h
    · obtain ⟨j, hj'⟩ := exists_pow_lt_of_lt_one (div_pos hτn hτ0) (by norm_num : (19 / 20 : ℝ) < 1)
      have h1 := hj j
      rw [max_eq_right ((lt_div_iff₀ hτ0).mp hj').le] at h1
      exact fun i => cap_num' hl (hr.score_le_of_highAt_none ctx hnd le_rfl hτn h1 i)
  exact ⟨hs, hr.phi_le ctx hact le_rfl hr.hparams.2.2.1 hτn hτle hs⟩

/-- Helper: `selectPrimaryOrFail` preserves `RichInvariant` and `phiVal`. -/
private lemma selectPrimaryOrFail_invariant (r : RichHeatState ctx) (hr : RichInvariant ctx r)
    (hact : r.status = .active) (x : {w // w ∈ ctx.D.extCoords})
    (hloc_x : ∃ b ∈ ctx.D.inp.B, (torusL1Dist L x.1 b : ℝ) ≤ (1 / 2 : ℝ) * ctx.D.inp.t ^ (-4 : ℝ))
    (hsc_x : 2 * ctx.l ≤ ctx.safeRowScore r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau) (extInQ ctx.D x)) :
    RichInvariant ctx (selectPrimaryOrFail ctx r x) ∧
    (selectPrimaryOrFail ctx r x).phiVal = r.phiVal := by
  unfold selectPrimaryOrFail; dsimp only; split_ifs with hdef
  · refine ⟨{
      hinit_cell := fun _ => hr.hinit_cell (by rw [hact]; decide)
      hcell_sub := fun _ => hr.hcell_sub (by rw [hact]; decide)
      hcell_len := fun _ => hr.hcell_len (by rw [hact]; decide)
      hlev_lt := hr.hlev_lt
      hparams := hr.hparams
      hT_sub := hr.hT_sub
      hT_card := hr.hT_card
      hT_loc := hr.hT_loc
      hy_out := hr.hy_out
      hy_T := hr.hy_T
      hinv := fun _ => hr.hinv (by rw [hact]; decide)
      hG_op := fun _ => hr.hG_op (Or.inl hact)
      hP1 := fun _ => hr.hP1 (Or.inl hact)
      hP2 := fun _ => hr.hP2 (Or.inl hact)
      hP4 := fun _ => hr.hP4 (Or.inl hact)
      hP4_comp := fun h => by simp at h
      hcomp_exit := fun h => by simp at h
      hpiv_loc := fun _ c hc => by
        simp only [Option.some.injEq] at hc; subst hc
        rcases hloc_x with ⟨b, hbB, hdist⟩
        exact ⟨⟨b, hbB, by linarith [Real.rpow_pos_of_pos ctx.D.inp.ht_pos (-4 : ℝ)]⟩,
          fun _ => ⟨rfl, rfl, rfl, ⟨b, hbB, hdist⟩, hsc_x,
            hdef.trans (ctx.D.inp.κ.mul_le (Real.rpow_nonneg ctx.D.inp.ht_pos.le _))⟩, fun h => by simp at h⟩
      hblock := fun _ => ⟨Finset.empty_subset _, Nat.zero_le _, fun _ h => absurd h (Finset.notMem_empty _),
        fun h => h.elim (fun ⟨_, hw⟩ => absurd hw (Finset.notMem_empty _)) (fun hne => absurd rfl hne)⟩
      hq_loc := fun _ _ h => by simp at h
      hcnts := fun _ => ⟨(hr.hcnts hact).1, (hr.hcnts hact).2.1, fun hnl => ⟨((hr.hcnts hact).2.2 hnl).1, rfl⟩⟩
      hphi_lo := hr.hphi_lo
      hphi_hi := hr.hphi_hi
      hphi_eq := fun _ => hr.hphi_eq (Or.inl hact)
      hrev_sub := hr.hrev_sub
      hprim_def_nn := hr.hprim_def_nn }, rfl⟩
  · refine ⟨{
      hinit_cell := fun _ => hr.hinit_cell (by rw [hact]; decide)
      hcell_sub := fun _ => hr.hcell_sub (by rw [hact]; decide)
      hcell_len := fun _ => hr.hcell_len (by rw [hact]; decide)
      hlev_lt := hr.hlev_lt
      hparams := hr.hparams
      hT_sub := hr.hT_sub
      hT_card := hr.hT_card
      hT_loc := hr.hT_loc
      hy_out := hr.hy_out
      hy_T := hr.hy_T
      hinv := fun _ => hr.hinv (by rw [hact]; decide)
      hG_op := fun h => by simp at h
      hP1 := fun h => by simp at h
      hP2 := fun h => by simp at h
      hP4 := fun h => by simp at h
      hP4_comp := fun h => by simp at h
      hcomp_exit := fun h => by simp at h
      hpiv_loc := fun h => by simp at h
      hblock := fun h => by simp at h
      hq_loc := fun h => by simp at h
      hcnts := fun h => by simp at h
      hphi_lo := hr.hphi_lo
      hphi_hi := hr.hphi_hi
      hphi_eq := fun h => by simp at h
      hrev_sub := hr.hrev_sub
      hprim_def_nn := hr.hprim_def_nn }, rfl⟩

/-- Preservation of `RichInvariant` and `phiVal` upper bound across `advanceLevels`. -/
lemma advanceLevels_invariant (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) :
    ∀ (fuel : ℕ) (r : RichHeatState ctx),
      RichInvariant ctx r → r.status = .active → r.queue = [] → r.blockRevs = ∅ →
      r.level + fuel = ctx.J_max →
      RichInvariant ctx (advanceLevels ctx a fuel r) ∧
      (advanceLevels ctx a fuel r).phiVal ≤ r.phiVal + (fuel : ℝ) * ctx.D.inp.t ^ (2400 : ℕ) := by
  intro fuel; induction fuel with
  | zero => intro r hr _ _ _ hlev; have := hr.hlev_lt; omega
  | succ f ih =>
    intro r hr hact hq hbr hlev_eq
    have hlt : r.level < ctx.J_max := hr.hlev_lt
    have hnd : r.status ≠ .deadBranch := by rw [hact]; decide
    have hy := hr.y_props ctx
    have hl_pos : 0 < ctx.l := Real.rpow_pos_of_pos ctx.D.inp.ht_pos (1 + ePar)
    dsimp only [advanceLevels]
    cases hfp : findHighScorePivot ctx r with
    | some x =>
      have hx_sp : x ∉ r.readSet ∧ 2 * ctx.l ≤ ctx.safeRowScore r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau) (extInQ ctx.D x) :=
        findHighScorePivot_spec ctx hfp
      have hloc_x : ∃ b ∈ ctx.D.inp.B, (torusL1Dist L x.1 b : ℝ) ≤ (1 / 2 : ℝ) * ctx.D.inp.t ^ (-4 : ℝ) := by
        have hM := hr.regMat_posDef ctx hnd
        have hsc := hx_sp.2; unfold HeatExecCtx.safeRowScore at hsc; dsimp only at hsc
        have hxR : extInQ ctx.D x ∈ qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp x.2).1).1,
             fun hu => (Finset.mem_union.mp hu).elim (Finset.mem_sdiff.mp x.2).2
               (fun hT => by
                 rcases Finset.mem_image.mp hT with ⟨w, hw, hweq⟩
                 have hxw : x = w := Subtype.ext hweq.symm
                 rw [← hxw] at hw; exact hx_sp.1 hw)⟩⟩
        rw [dite_eq_left hM, dite_eq_left hxR] at hsc
        exact ctx.hloc_score r.T_ext (hr.hT_sub.trans (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Subset.rfl))
          hr.hT_card r.yCur r.E_cur r.G_full hr.hparams.2.2.1 (mul_pos hr.hparams.1 hr.hparams.2.2.2.1).le
          hy.2.1 hy.2.2 (hr.hinv hnd).1 (hr.hinv hnd).2.1 hM ⟨_, hxR⟩ hsc
      obtain ⟨hinv', hphi'⟩ := selectPrimaryOrFail_invariant ctx r hr hact x hloc_x hx_sp.2
      exact ⟨hinv', by rw [hphi']; linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (f + 1)) (pow_nonneg ctx.D.inp.ht_pos.le 2400)]⟩
    | none =>
      have hM0 := hr.regMat_posDef ctx hnd
      dsimp only; rw [dite_eq_left hlt]
      set τ_next := scheduleTau ctx.D.inp.t (r.level + 1)
      have hτn_pos : 0 < τ_next := by
        dsimp only [τ_next]; rw [scheduleTau_eq_pow ctx.D.inp.t (r.level + 1) (by omega)]; exact pow_pos ctx.D.inp.ht_pos _
      have hτn_le : τ_next ≤ r.tau := hr.hparams.2.2.2.2.1
      have hBd : ∀ b ∈ ctx.D.inp.B, 0 < -(r.yCur b).im := fun b hb =>
        lt_of_lt_of_le (mul_pos ctx.D.hcD_pos ctx.D.inp.ht_pos)
          (hy.2.2 b (Finset.mem_sdiff.mpr ⟨ctx.D.inp.hB_sub_A0 hb, fun hT => (Finset.mem_sdiff.mp (hr.hT_sub hT)).2 hb⟩)).1
      split_ifs with hcond hJ h0
      · -- the first grid point with a high score
        let β' := ((ridgePick ctx r τ_next).get hcond).1
        let τ' := ((ridgePick ctx r τ_next).get hcond).2.1
        let x := ((ridgePick ctx r τ_next).get hcond).2.2
        obtain ⟨hβ'0, hβ'le, hτ'lo, hτ'hi, hxnot, hsc_all', hsc_x', hphi_le'⟩ :=
          hr.ridge_spec ctx hact hfp hτn_pos hτn_le hcond
        have hτ'pos : 0 < τ' := hτn_pos.trans_le hτ'lo
        have hM' := regMat_posDef_cutBox ctx.D r.T_ext r.yCur r.E_cur r.G_full (hr.hinv hnd).1 hBd hβ'0 (mul_pos hr.hparams.1 hτ'pos)
        have hxR : extInQ ctx.D x ∈ qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ r.T_ext)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp x.2).1).1,
             fun hu => (Finset.mem_union.mp hu).elim (Finset.mem_sdiff.mp x.2).2
               (fun hT => by
                 rcases Finset.mem_image.mp hT with ⟨w, hw, hweq⟩
                 have hxw : x = w := Subtype.ext hweq.symm
                 rw [← hxw] at hw; exact hxnot hw)⟩⟩
        have hloc_x : ∃ b ∈ ctx.D.inp.B, (torusL1Dist L x.1 b : ℝ) ≤ (1 / 2 : ℝ) * ctx.D.inp.t ^ (-4 : ℝ) := by
          have hsc : 2 * ctx.l ≤ ctx.safeRowScore r.T_ext r.yCur r.G_full β' (r.rho0 * τ') (extInQ ctx.D x) := hsc_x'
          unfold HeatExecCtx.safeRowScore at hsc; dsimp only at hsc
          rw [dite_eq_left hM', dite_eq_left hxR] at hsc
          exact ctx.hloc_score r.T_ext (hr.hT_sub.trans (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Subset.rfl))
            hr.hT_card r.yCur r.E_cur r.G_full hβ'0 (mul_pos hr.hparams.1 hτ'pos).le
            hy.2.1 hy.2.2 (hr.hinv hnd).1 (hr.hinv hnd).2.1 hM' ⟨_, hxR⟩ hsc
        let r₁ : RichHeatState ctx :=
          { r with
            beta := β', tau := τ', baseScoreInc := r.cumScoreInc, nextPivot := none,
            phiVal := ctx.safeScorePhi r.T_ext r.yCur r.G_full β' (r.rho0 * τ') }
        have hr₁ : RichInvariant ctx r₁ :=
          { hinit_cell := hr.hinit_cell, hcell_sub := hr.hcell_sub, hcell_len := hr.hcell_len
            hlev_lt := hr.hlev_lt
            hparams := ⟨hr.hparams.1, hr.hparams.2.1, hβ'0, hτ'pos, hτ'lo, hτ'hi.trans hr.hparams.2.2.2.2.2⟩
            hT_sub := hr.hT_sub, hT_card := hr.hT_card, hT_loc := hr.hT_loc
            hy_out := hr.hy_out, hy_T := hr.hy_T, hinv := hr.hinv
            hG_op := fun _ => hr.hG_op (Or.inl hact), hP1 := fun _ => hr.hP1 (Or.inl hact)
            hP2 := fun _ => hr.hP2 (Or.inl hact)
            hP4 := fun _ i => (hsc_all' i).trans (by linarith only [hl_pos])
            hP4_comp := fun h => by simp [r₁, hact] at h
            hcomp_exit := fun h => by simp [r₁, hact] at h
            hpiv_loc := fun _ _ hc => by simp [r₁] at hc
            hblock := fun _ => hr.hblock hact
            hq_loc := fun _ e he => hr.hq_loc hact e he
            hcnts := fun _ => hr.hcnts hact
            hphi_lo := ctx.safeScorePhi_ge r.T_ext r.yCur r.G_full hβ'0 (mul_pos hr.hparams.1 hτ'pos).le
            hphi_hi := ctx.safeScorePhi_le r.T_ext r.yCur r.G_full hβ'0 (mul_pos hr.hparams.1 hτ'pos).le
            hphi_eq := fun _ => rfl, hrev_sub := hr.hrev_sub, hprim_def_nn := hr.hprim_def_nn }
        obtain ⟨hinv', hphi'⟩ := selectPrimaryOrFail_invariant ctx r₁ hr₁ hact x hloc_x hsc_x'
        exact ⟨hinv', by rw [hphi']; dsimp only [r₁]; linarith only [hphi_le', mul_nonneg (Nat.cast_nonneg (α := ℝ) (f + 1)) (pow_nonneg ctx.D.inp.ht_pos.le 2400)]⟩
      all_goals
        have hchk_res := hr.ridge_none ctx hact hτn_pos hτn_le hcond
        have hchk_phi_lo := ctx.safeScorePhi_ge r.T_ext r.yCur r.G_full le_rfl (mul_pos hr.hparams.1 hτn_pos).le
        have hchk_phi_hi := ctx.safeScorePhi_le r.T_ext r.yCur r.G_full le_rfl (mul_pos hr.hparams.1 hτn_pos).le
        have hfuel_nn : 0 ≤ ((f + 1 : ℕ) : ℝ) * ctx.D.inp.t ^ (2400 : ℕ) := by positivity
      · -- Case `r.level + 1 = ctx.J_max`: complete at `J_max`
        refine ⟨{
          hinit_cell := fun _ => hr.hinit_cell hnd, hcell_sub := fun _ => hr.hcell_sub hnd, hcell_len := fun _ => hr.hcell_len hnd
          hlev_lt := hr.hlev_lt
          hparams := ⟨hr.hparams.1, hr.hparams.2.1, le_rfl, hτn_pos, le_rfl, hτn_le.trans hr.hparams.2.2.2.2.2⟩
          hT_sub := hr.hT_sub, hT_card := hr.hT_card, hT_loc := hr.hT_loc, hy_out := hr.hy_out, hy_T := hr.hy_T
          hinv := fun _ => hr.hinv hnd, hG_op := fun _ => hr.hG_op (Or.inl hact), hP1 := fun _ => hr.hP1 (Or.inl hact)
          hP2 := fun _ => hr.hP2 (Or.inl hact)
          hP4 := fun _ i => (hchk_res.1 i).trans (by linarith only [hl_pos])
          hP4_comp := fun _ => ⟨rfl, hchk_res.1⟩
          hcomp_exit := fun _ => Or.inl ⟨rfl, hJ, congrArg (scheduleTau ctx.D.inp.t) hJ⟩
          hpiv_loc := fun h => by simp at h, hblock := fun h => by simp at h, hq_loc := fun h => by simp at h
          hcnts := fun h => by simp at h, hphi_lo := hchk_phi_lo, hphi_hi := hchk_phi_hi, hphi_eq := fun _ => rfl
          hrev_sub := hr.hrev_sub, hprim_def_nn := hr.hprim_def_nn },
          by dsimp only; linarith only [hchk_res.2, hfuel_nn]⟩
      · -- Case `childIdx.val = 0`: complete on exit region
        refine ⟨{
          hinit_cell := fun _ => hr.hinit_cell hnd, hcell_sub := fun _ => hr.hcell_sub hnd, hcell_len := fun _ => hr.hcell_len hnd
          hlev_lt := hr.hlev_lt
          hparams := ⟨hr.hparams.1, hr.hparams.2.1, le_rfl, hτn_pos, le_rfl, hτn_le.trans hr.hparams.2.2.2.2.2⟩
          hT_sub := hr.hT_sub, hT_card := hr.hT_card, hT_loc := hr.hT_loc, hy_out := hr.hy_out, hy_T := hr.hy_T
          hinv := fun _ => hr.hinv hnd, hG_op := fun _ => hr.hG_op (Or.inl hact), hP1 := fun _ => hr.hP1 (Or.inl hact)
          hP2 := fun _ => hr.hP2 (Or.inl hact)
          hP4 := fun _ i => (hchk_res.1 i).trans (by linarith only [hl_pos])
          hP4_comp := fun _ => ⟨rfl, hchk_res.1⟩
          hcomp_exit := fun _ => Or.inr ⟨by dsimp only; omega, rfl, rfl⟩
          hpiv_loc := fun h => by simp at h, hblock := fun h => by simp at h, hq_loc := fun h => by simp at h
          hcnts := fun h => by simp at h, hphi_lo := hchk_phi_lo, hphi_hi := hchk_phi_hi, hphi_eq := fun _ => rfl
          hrev_sub := hr.hrev_sub, hprim_def_nn := hr.hprim_def_nn },
          by dsimp only; linarith only [hchk_res.2, hfuel_nn]⟩
      · -- Case `childIdx.val ≠ 0`: match `childSubdivAt`
        set α_next := r.rho0 * τ_next
        have hαn_pos : 0 < α_next := mul_pos hr.hparams.1 hτn_pos
        cases hch : ctx.childSubdivAt r.T_ext r.yCur r.cellLo r.cellHi α_next (a.2 ⟨r.level, hlt⟩) with
        | none =>
          refine ⟨{
            hinit_cell := fun h => absurd rfl h, hcell_sub := fun h => absurd rfl h, hcell_len := fun h => absurd rfl h
            hlev_lt := hr.hlev_lt
            hparams := ⟨hr.hparams.1, hr.hparams.2.1, le_rfl, hτn_pos, le_rfl, hτn_le.trans hr.hparams.2.2.2.2.2⟩
            hT_sub := hr.hT_sub, hT_card := hr.hT_card, hT_loc := hr.hT_loc, hy_out := hr.hy_out, hy_T := hr.hy_T
            hinv := fun h => absurd rfl h, hG_op := fun h => by simp at h, hP1 := fun h => by simp at h
            hP2 := fun h => by simp at h, hP4 := fun h => by simp at h, hP4_comp := fun h => by simp at h
            hcomp_exit := fun h => by simp at h, hpiv_loc := fun h => by simp at h, hblock := fun h => by simp at h
            hq_loc := fun h => by simp at h, hcnts := fun h => by simp at h
            hphi_lo := hchk_phi_lo, hphi_hi := hchk_phi_hi, hphi_eq := fun h => by simp at h
            hrev_sub := hr.hrev_sub, hprim_def_nn := hr.hprim_def_nn },
            by dsimp only; linarith only [hchk_res.2, hfuel_nn]⟩
        | some p =>
          dsimp only
          by_cases hE' : ctx.D.E_lo < p.2 ∧ p.1 < ctx.D.E_hi
          · rw [ite_eq_left hE']
            obtain ⟨idx0, hidx0⟩ := hr.hinit_cell hnd
            have hic := ctx.initCells_spec.1 idx0 _ hidx0
            have hcs := hr.hcell_sub hnd
            have hys := hr.ySharp_props ctx
            have hp_sp := (ctx.childSubdivAt_spec r.T_ext r.yCur hr.hT_sub hr.hT_card hr.hT_loc hys.1 hys.2.1 hys.2.2
              (hic.1.trans hcs.1) hcs.2.1 (hcs.2.2.1.trans hic.2.2.1) hαn_pos).2.1 _ p hch
            set E_next := (p.1 + p.2) / 2
            set G_next := (cutSchrodingerMat L ctx.D.inp.Q r.yCur E_next)⁻¹
            have hEn_Ioo : E_next ∈ Set.Ioo ctx.D.E_lo ctx.D.E_hi := by
              have h1 : ctx.D.E_lo ≤ p.1 := (hic.1.trans hcs.1).trans hp_sp.1
              have h2 : p.2 ≤ ctx.D.E_hi := hp_sp.2.2.1.trans (hcs.2.2.1.trans hic.2.2.1)
              exact ⟨by dsimp only [E_next]; linarith, by dsimp only [E_next]; linarith⟩
            have hEn_Icc : E_next ∈ Set.Icc p.1 p.2 := ⟨by dsimp only [E_next]; linarith [hp_sp.2.1], by dsimp only [E_next]; linarith [hp_sp.2.1]⟩
            have hEn_init : E_next ∈ Set.Icc r.initLo r.initHi :=
              ⟨hcs.1.trans (hp_sp.1.trans hEn_Icc.1), hEn_Icc.2.trans (hp_sp.2.2.1.trans hcs.2.2.1)⟩
            have hEc_init : r.E_cur ∈ Set.Icc r.initLo r.initHi := ⟨hcs.1.trans hcs.2.2.2.2.1, hcs.2.2.2.2.2.trans hcs.2.2.1⟩
            obtain ⟨C_G0, hCG0_nn, hρC0, hG0_op⟩ := hic.2.2.2.2.2.2.1
            have hGeq : r.G_full = (cutSchrodingerMat L ctx.D.inp.Q r.yCur r.E_cur)⁻¹ :=
              (Matrix.inv_eq_right_inv (hr.hinv hnd).1).symm
            have hwd := heat_cutBox_woodbury_motion ctx.D ctx.ht_ok r.T_ext hr.hT_sub hr.hT_card hr.hT_loc r.yCur
              hr.hy_out (fun x hx => (hr.hy_T x hx).1) (fun x hx => (hr.hy_T x hx).2)
              hic.1 hic.2.2.1 hic.2.2.2.1 hic.2.2.2.2.1 hCG0_nn hρC0 hG0_op hic.2.2.2.2.2.2.2
              hEc_init hEn_init (hGeq ▸ hr.hP1 (Or.inl hact))
            have hsh := heat_checkpoint_score_shift ctx.D ctx.ht_ok r.T_ext hr.hT_sub r.yCur r.E_cur E_next
              r.G_full G_next hr.hparams.1 r.level
              ((abs_le.mpr ⟨by linarith [hcs.2.2.2.2.1, hcs.2.2.2.2.2, hp_sp.1, hp_sp.2.2.1, hEn_Icc.1, hEn_Icc.2],
                by linarith [hcs.2.2.2.2.1, hcs.2.2.2.2.2, hp_sp.1, hp_sp.2.2.1, hEn_Icc.1, hEn_Icc.2]⟩).trans (hr.hcell_len hnd))
              hy.2.1 (fun x hx => (hy.2.2 x hx).1) (hr.hinv hnd).1 (hr.hinv hnd).2.1 hwd.2.2.2.1 hwd.2.2.2.2.1 hwd.2.2.2.2.2.2.1
            have hphi_sh : ctx.safeScorePhi r.T_ext r.yCur G_next 0 α_next ≤
                ctx.safeScorePhi r.T_ext r.yCur r.G_full 0 α_next + ctx.D.inp.t ^ (2400 : ℕ) := by
              have hMc := regMat_posDef_cutBox ctx.D r.T_ext r.yCur r.E_cur r.G_full (hr.hinv hnd).1 hBd le_rfl hαn_pos
              have hMn := regMat_posDef_cutBox ctx.D r.T_ext r.yCur E_next G_next hwd.2.2.2.1 hBd le_rfl hαn_pos
              unfold HeatExecCtx.safeScorePhi; dsimp only; rw [dite_eq_left hMn, dite_eq_left hMc]
              unfold HeatExecCtx.l; linarith [(abs_le.mp hsh.2.2).2]
            set r_child := advanceChildState ctx r p τ_next
            have hlev_child : r_child.level < ctx.J_max := by change r.level + 1 < ctx.J_max; omega
            by_cases hfail' : advanceChildFail ctx r p τ_next
            · rw [ite_eq_left hfail']
              refine ⟨{
                hinit_cell := fun _ => ⟨idx0, hidx0⟩
                hcell_sub := fun _ => ⟨hcs.1.trans hp_sp.1, hp_sp.2.1, hp_sp.2.2.1.trans hcs.2.2.1, hEn_Ioo, hEn_Icc⟩
                hcell_len := fun _ => hp_sp.2.2.2
                hlev_lt := hlev_child
                hparams := ⟨hr.hparams.1, hr.hparams.2.1, le_rfl, hτn_pos,
                  scheduleTau_succ_le ctx.D.inp.ht_pos ctx.ht1 (r.level + 1), le_rfl⟩
                hT_sub := hr.hT_sub, hT_card := hr.hT_card, hT_loc := hr.hT_loc, hy_out := hr.hy_out, hy_T := hr.hy_T
                hinv := fun _ => ⟨hwd.2.2.2.1, hwd.2.2.2.2.1, hwd.2.2.2.2.2.1⟩
                hG_op := fun h => by simp at h, hP1 := fun h => by simp at h, hP2 := fun h => by simp at h
                hP4 := fun h => by simp at h, hP4_comp := fun h => by simp at h, hcomp_exit := fun h => by simp at h
                hpiv_loc := fun h => by simp at h, hblock := fun h => by simp at h, hq_loc := fun h => by simp at h
                hcnts := fun h => by simp at h
                hphi_lo := ctx.safeScorePhi_ge r.T_ext r.yCur G_next le_rfl hαn_pos.le
                hphi_hi := ctx.safeScorePhi_le r.T_ext r.yCur G_next le_rfl hαn_pos.le
                hphi_eq := fun h => by simp at h, hrev_sub := hr.hrev_sub, hprim_def_nn := hr.hprim_def_nn }, ?_⟩
              have h1 : (1 : ℝ) * ctx.D.inp.t ^ (2400 : ℕ) ≤ ((f + 1 : ℕ) : ℝ) * ctx.D.inp.t ^ (2400 : ℕ) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_pos f) (pow_nonneg ctx.D.inp.ht_pos.le _)
              change ctx.safeScorePhi r.T_ext r.yCur G_next 0 α_next ≤ _
              linarith only [hphi_sh, hchk_res.2, h1]
            · rw [ite_eq_right hfail']
              unfold advanceChildFail at hfail'; dsimp only at hfail'; push Not at hfail'
              obtain ⟨hP1b, hP2b, hP4b⟩ := hfail'
              have hP1t : checkP1 ctx G_next = true := Bool.eq_true_of_not_eq_false hP1b
              have hP2t : checkP2 ctx r_child = true := Bool.eq_true_of_not_eq_false hP2b
              have hP4t : checkP4 ctx r.T_ext r.yCur G_next 0 α_next = true := Bool.eq_true_of_not_eq_false hP4b
              have hr_child : RichInvariant ctx r_child :=
                { hinit_cell := fun _ => ⟨idx0, hidx0⟩
                  hcell_sub := fun _ => ⟨hcs.1.trans hp_sp.1, hp_sp.2.1, hp_sp.2.2.1.trans hcs.2.2.1, hEn_Ioo, hEn_Icc⟩
                  hcell_len := fun _ => hp_sp.2.2.2
                  hlev_lt := hlev_child
                  hparams := ⟨hr.hparams.1, hr.hparams.2.1, le_rfl, hτn_pos,
                    scheduleTau_succ_le ctx.D.inp.ht_pos ctx.ht1 (r.level + 1), le_rfl⟩
                  hT_sub := hr.hT_sub, hT_card := hr.hT_card, hT_loc := hr.hT_loc, hy_out := hr.hy_out, hy_T := hr.hy_T
                  hinv := fun _ => ⟨hwd.2.2.2.1, hwd.2.2.2.2.1, hwd.2.2.2.2.2.1⟩
                  hG_op := fun _ => hwd.2.2.2.2.2.2.1
                  hP1 := fun _ => by exact checkP1_le ctx hP1t
                  hP2 := fun _ => by exact checkP2_le ctx hP2t
                  hP4 := fun _ => by exact checkP4_le ctx hP4t
                  hP4_comp := fun h => by change r.status = .completed at h; rw [hact] at h; simp at h
                  hcomp_exit := fun h => by change r.status = .completed at h; rw [hact] at h; simp at h
                  hpiv_loc := fun _ _ hc => by change none = some _ at hc; simp at hc
                  hblock := fun _ => hr.hblock hact
                  hq_loc := fun _ e he => hr.hq_loc hact e he
                  hcnts := fun _ => hr.hcnts hact
                  hphi_lo := ctx.safeScorePhi_ge r.T_ext r.yCur G_next le_rfl hαn_pos.le
                  hphi_hi := ctx.safeScorePhi_le r.T_ext r.yCur G_next le_rfl hαn_pos.le
                  hphi_eq := fun _ => rfl, hrev_sub := hr.hrev_sub, hprim_def_nn := hr.hprim_def_nn }
              obtain ⟨hinv_rec, hphi_rec⟩ := ih r_child hr_child hact hq hbr (by change (r.level + 1) + f = ctx.J_max; omega)
              refine ⟨hinv_rec, hphi_rec.trans ?_⟩
              have hcast : ((f + 1 : ℕ) : ℝ) = (f : ℝ) + 1 := by push_cast; ring
              rw [hcast]; change ctx.safeScorePhi r.T_ext r.yCur G_next 0 α_next + (f : ℝ) * ctx.D.inp.t ^ (2400 : ℕ) ≤ _
              linarith only [hphi_sh, hchk_res.2]
          · rw [ite_eq_right hE']
            refine ⟨{
              hinit_cell := fun h => absurd rfl h, hcell_sub := fun h => absurd rfl h, hcell_len := fun h => absurd rfl h
              hlev_lt := hr.hlev_lt
              hparams := ⟨hr.hparams.1, hr.hparams.2.1, le_rfl, hτn_pos, le_rfl, hτn_le.trans hr.hparams.2.2.2.2.2⟩
              hT_sub := hr.hT_sub, hT_card := hr.hT_card, hT_loc := hr.hT_loc, hy_out := hr.hy_out, hy_T := hr.hy_T
              hinv := fun h => absurd rfl h, hG_op := fun h => by simp at h, hP1 := fun h => by simp at h
              hP2 := fun h => by simp at h, hP4 := fun h => by simp at h, hP4_comp := fun h => by simp at h
              hcomp_exit := fun h => by simp at h, hpiv_loc := fun h => by simp at h, hblock := fun h => by simp at h
              hq_loc := fun h => by simp at h, hcnts := fun h => by simp at h
              hphi_lo := hchk_phi_lo, hphi_hi := hchk_phi_hi, hphi_eq := fun h => by simp at h
              hrev_sub := hr.hrev_sub, hprim_def_nn := hr.hprim_def_nn },
              by dsimp only; linarith only [hchk_res.2, hfuel_nn]⟩

/-- `richInit` satisfies `RichInvariant` for every prescribed branch address `a`. -/
lemma richInit_invariant (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) :
    RichInvariant ctx (richInit ctx a) := by
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1
  have hdead : RichInvariant ctx (deadRichState ctx) :=
    { hinit_cell := fun h => absurd rfl h, hcell_sub := fun h => absurd rfl h, hcell_len := fun h => absurd rfl h
      hlev_lt := by change 0 < ctx.J_max; unfold HeatExecCtx.J_max; omega
      hparams := ⟨zero_lt_one, le_rfl, Real.rpow_nonneg ht0.le _, zero_lt_one,
        scheduleTau_succ_le ht0 ht1 0, by change 1 ≤ scheduleTau ctx.D.inp.t 0; simp [scheduleTau]⟩
      hT_sub := by simp [deadRichState, RichHeatState.T_ext]
      hT_card := by simp [deadRichState, RichHeatState.T_ext]; positivity
      hT_loc := by simp [deadRichState, RichHeatState.T_ext]
      hy_out := fun _ _ => rfl
      hy_T := by simp [deadRichState, RichHeatState.T_ext]
      hinv := fun h => absurd rfl h, hG_op := fun h => by simp [deadRichState] at h
      hP1 := fun h => by simp [deadRichState] at h, hP2 := fun h => by simp [deadRichState] at h
      hP4 := fun h => by simp [deadRichState] at h, hP4_comp := fun h => by simp [deadRichState] at h
      hcomp_exit := fun h => by simp [deadRichState] at h, hpiv_loc := fun h => by simp [deadRichState] at h
      hblock := fun h => by simp [deadRichState] at h, hq_loc := fun h => by simp [deadRichState] at h
      hcnts := fun h => by simp [deadRichState] at h
      hphi_lo := by
        simp only [deadRichState]; unfold HeatExecCtx.l
        have := Real.rpow_pos_of_pos ht0 (1 + ePar); have := Real.rpow_pos_of_pos ht0 (-nuPar)
        linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 10) ‹0 < ctx.D.inp.t ^ (1 + ePar)›) ‹0 < ctx.D.inp.t ^ (-nuPar)›]
      hphi_hi := by simp only [deadRichState]; exact Real.rpow_nonneg ht0.le _
      hphi_eq := fun h => by simp [deadRichState] at h
      hrev_sub := Finset.Subset.rfl, hprim_def_nn := le_rfl }
  unfold richInit
  cases hc : ctx.initCells a.1 with
  | none => exact hdead
  | some c =>
    dsimp only; split_ifs with hE
    · have hic := ctx.initCells_spec.1 a.1 c hc
      set E0 := (c.1 + c.2.1) / 2
      set G0 := (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 E0)⁻¹
      set β0 := ctx.D.inp.t ^ (-10 : ℝ)
      have hE0_Ioo : E0 ∈ Set.Ioo ctx.D.E_lo ctx.D.E_hi :=
        ⟨by dsimp only [E0]; linarith [hic.1, hE.1], by dsimp only [E0]; linarith [hic.2.2.1, hE.2]⟩
      have hE0_Icc : E0 ∈ Set.Icc c.1 c.2.1 := ⟨by dsimp only [E0]; linarith [hic.2.1], by dsimp only [E0]; linarith [hic.2.1]⟩
      obtain ⟨C_G0, hCG0_nn, hρC0, hG0_op⟩ := hic.2.2.2.2.2.2.1
      have hP1_0 : ∀ i j : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ heatNearSet ctx.D.inp → j.1 ∈ heatNearSet ctx.D.inp →
          (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * ‖G0 i j‖ ≤ 2 * ctx.D.inp.A_bound := fun i j hi hj => by
        have h1 := ctx.D.hG0_spatial E0 hE0_Ioo i.1 hi j.1 hj
        have hi_eq : (⟨i.1, ctx.D.inp.hA0_sub_Q (Finset.mem_filter.mp hi).1⟩ : {w // w ∈ ctx.D.inp.Q}) = i := Subtype.ext rfl
        have hj_eq : (⟨j.1, ctx.D.inp.hA0_sub_Q (Finset.mem_filter.mp hj).1⟩ : {w // w ∈ ctx.D.inp.Q}) = j := Subtype.ext rfl
        rw [hi_eq, hj_eq] at h1; linarith [ctx.D.inp.hA_ge1]
      have hwd := heat_cutBox_woodbury_motion ctx.D ctx.ht_ok ∅ (Finset.empty_subset _) (by simp; positivity)
        (fun _ h => absurd h (Finset.notMem_empty _)) ctx.D.inp.y0 (fun _ _ => rfl)
        (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _))
        hic.1 hic.2.2.1 hic.2.2.2.1 hic.2.2.2.2.1 hCG0_nn hρC0 hG0_op hic.2.2.2.2.2.2.2 hE0_Icc hE0_Icc hP1_0
      have hN_pos : 0 < ctx.N := by
        unfold HeatExecCtx.N; refine Nat.floor_pos.mpr ?_
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by unfold ehPar; norm_num)
      let r0 : RichHeatState ctx :=
        { status := .active, readSet := ∅, yCur := ctx.D.inp.y0, initLo := c.1, initHi := c.2.1, rho0 := c.2.2
          E_cur := E0, cellLo := c.1, cellHi := c.2.1, tau := 1, beta := β0, level := 0, G_full := G0
          isExtra := false, nextPivot := none, queue := [], blockOrigin := SiteOrd.firstSite ctx.D.inp.B
          blockRevs := ∅, revCenters := ∅, extraCount := 0, extraRevCount := 0, primCount := 0, primDefectSq := 0
          histH := fun _ _ => 0, cumScoreInc := fun _ => 0, baseScoreInc := fun _ => 0
          phiVal := ctx.safeScorePhi ∅ ctx.D.inp.y0 G0 β0 c.2.2, exitExcl := none }
      have hT0 : r0.T_ext = ∅ := by simp [r0, RichHeatState.T_ext]
      have hP2_0 : ∀ i : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ heatNearSet ctx.D.inp →
          lpNorm4 (r0.frozenRow ctx i) ≤ 2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4) := fun i hi => by
        have hrow := ctx.D.hG0_row4 E0 hE0_Ioo i.1 hi
        have heq_sum : ∑ j : {w // w ∈ ctx.D.inp.Q}, ‖r0.frozenRow ctx i j‖ ^ 4 =
            ctx.D.inp.t ^ 2 * ∑ j ∈ ctx.D.inp.A0.attach,
              ‖G0 ⟨i.1, ctx.D.inp.hA0_sub_Q (Finset.mem_filter.mp hi).1⟩ ⟨j.1, ctx.D.inp.hA0_sub_Q j.2⟩‖ ^ 4 := by
          have hiA : i.1 ∈ ctx.D.inp.A0 \ (∅ : Finset (Torus3D L)) := by simpa using (Finset.mem_filter.mp hi).1
          have hfr : ∀ j : {w // w ∈ ctx.D.inp.Q}, ‖r0.frozenRow ctx i j‖ ^ 4 =
              if j.1 ∈ ctx.D.inp.A0 then ctx.D.inp.t ^ 2 * ‖G0 i j‖ ^ 4 else 0 := fun j => by
            have h1 : r0.frozenRow ctx i j = r0.liveRow ctx i j := by
              unfold RichHeatState.frozenRow; split_ifs <;> simp [r0] at *
            rw [h1]; simp only [RichHeatState.liveRow, hT0, Finset.sdiff_empty]
            by_cases hjA : j.1 ∈ ctx.D.inp.A0
            · simp only [hjA, ↓reduceIte, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
              rw [show (Real.sqrt ctx.D.inp.t) ^ 4 = ((Real.sqrt ctx.D.inp.t) ^ 2) ^ 2 by ring, Real.sq_sqrt ht0.le]
            · simp [hjA]
          simp_rw [hfr]; rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : {w // w ∈ ctx.D.inp.A0}))
            (fun _ _ => Finset.mem_attach _ _) (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
            (fun j _ => ⟨⟨j.1, ctx.D.inp.hA0_sub_Q j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Subtype.ext rfl⟩)
            (fun _ _ => rfl)
        unfold lpNorm4; rw [heq_sum]
        refine hrow.trans ?_
        unfold HeatExecCtx.H_val
        have hA := ctx.D.inp.hA_ge1; have hH : 0 ≤ (ctx.D.inp.t ^ (1 + deltaPar)) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (Real.rpow_nonneg ht0.le _) _
        nlinarith only [hA, hH]
      have hP4_0 : ∀ i : {w // w ∈ ctx.D.inp.Q}, ctx.safeRowScore ∅ ctx.D.inp.y0 G0 β0 (c.2.2 * 1) i ≤ 8 * ctx.l := fun i => by
        rw [mul_one]; unfold HeatExecCtx.safeRowScore; dsimp only; split_ifs with hM hi
        · refine (rowScore_le_rowNormSq_div_beta _ _ (Real.rpow_pos_of_pos ht0 _) hic.2.2.2.1.le hM ⟨i, hi⟩).trans ?_
          have h4 := cutBoxX_rowNormSq_le_four ctx.D ∅ (Finset.empty_subset _) ctx.D.inp.y0 E0 G0
            (fun x hxQ hx => ctx.D.hreal_T0 x hxQ (by simpa using hx))
            (fun x hx => (ctx.D.hdamp_A0 x (by simpa using hx)).1) hwd.1 hwd.2.1 ⟨i, hi⟩
          have hdiv : (4 : ℝ) / β0 ≤ 8 * ctx.l := by
            have hinv : (4 : ℝ) / β0 = 4 * ctx.D.inp.t ^ (10 : ℝ) := by
              dsimp only [β0]; rw [div_eq_mul_inv, ← Real.rpow_neg ht0.le, neg_neg]
            rw [hinv]; unfold HeatExecCtx.l
            have hpow : ctx.D.inp.t ^ (10 : ℝ) ≤ ctx.D.inp.t ^ (1 + ePar) :=
              Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ePar; norm_num)
            linarith [Real.rpow_pos_of_pos ht0 (1 + ePar)]
          exact (div_le_div_of_nonneg_right h4 (Real.rpow_nonneg ht0.le _)).trans hdiv
        · unfold HeatExecCtx.l; positivity
        · unfold HeatExecCtx.l; positivity
      have hr0 : RichInvariant ctx r0 :=
        { hinit_cell := fun _ => ⟨a.1, hc⟩
          hcell_sub := fun _ => ⟨le_rfl, hic.2.1, le_rfl, hE0_Ioo, hE0_Icc⟩
          hcell_len := fun _ => by simp only [r0, scheduleTau, mul_one]; exact hic.2.2.2.2.2.1
          hlev_lt := by change 0 < ctx.J_max; unfold HeatExecCtx.J_max; omega
          hparams := ⟨hic.2.2.2.1, hic.2.2.2.2.1, Real.rpow_nonneg ht0.le _, zero_lt_one,
            scheduleTau_succ_le ht0 ht1 0, by change 1 ≤ scheduleTau ctx.D.inp.t 0; simp [scheduleTau]⟩
          hT_sub := by rw [hT0]; exact Finset.empty_subset _
          hT_card := by rw [hT0]; simp; positivity
          hT_loc := by rw [hT0]; simp
          hy_out := fun _ _ => rfl, hy_T := by rw [hT0]; simp
          hinv := fun _ => ⟨hwd.1, hwd.2.1, hwd.2.2.1⟩
          hG_op := fun _ => hwd.2.2.2.2.2.2.1
          hP1 := fun _ => hP1_0, hP2 := fun _ => hP2_0
          hP4 := fun _ => by simpa [r0, hT0] using hP4_0
          hP4_comp := fun h => by simp [r0] at h, hcomp_exit := fun h => by simp [r0] at h
          hpiv_loc := fun _ _ h => by simp [r0] at h
          hblock := fun _ => ⟨Finset.empty_subset _, Nat.zero_le _, by simp [r0], by simp [r0]⟩
          hq_loc := fun _ _ h => by simp [r0] at h
          hcnts := fun _ => ⟨by simpa [r0] using hN_pos, fun _ => ⟨by simp [r0]; positivity, by simp [r0]; positivity, by simp [r0]; positivity⟩, fun _ => ⟨rfl, rfl⟩⟩
          hphi_lo := ctx.safeScorePhi_ge ∅ ctx.D.inp.y0 G0 (Real.rpow_nonneg ht0.le _) hic.2.2.2.1.le
          hphi_hi := ctx.safeScorePhi_le ∅ ctx.D.inp.y0 G0 (Real.rpow_nonneg ht0.le _) hic.2.2.2.1.le
          hphi_eq := fun _ => by simp [r0, hT0]
          hrev_sub := Finset.Subset.rfl, hprim_def_nn := le_rfl }
      exact (advanceLevels_invariant ctx a ctx.J_max r0 hr0 rfl rfl rfl (zero_add _)).1
    · exact hdead

/-- Preservation of `RichInvariant` AND pathwise Lyapunov upper bound across `richStepWith`. -/
lemma richStepWith_invariant (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (r : RichHeatState ctx) (hr : RichInvariant ctx r) (hact : r.status = .active)
    (c : {x // x ∈ ctx.D.extCoords}) (hnp : r.nextPivot = some c) (hcn : c ∉ r.readSet) (s : Bool) :
    let y' : Torus3D L → ℂ := Function.update r.yCur c.1
      (((if s then heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f else -heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f : ℝ) : ℂ))
    let G' := heatUpdatedG r.G_full (extInQ ctx.D c)
      (heatXi ctx.D.inp.t (heatDelta (ctx.D.inp.b_ext c.1) ctx.D.inp.lam ctx.D.inp.t_f s) (ctx.D.inp.r_ext c.1))
    RichInvariant ctx (richStepWith ctx a r c s) ∧
    (richStepWith ctx a r c s).phiVal ≤
      ctx.safeScorePhi (insert c.1 r.T_ext) y' G' r.beta (r.rho0 * r.tau) +
        (ctx.J_max : ℝ) * ctx.D.inp.t ^ (2400 : ℕ) := by
  classical
  intro y' G'
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1
  have hnd : r.status ≠ .deadBranch := by rw [hact]; decide
  have hy := hr.y_props ctx
  have hτ_le1 : r.tau ≤ 1 := hr.hparams.2.2.2.2.2.trans (by
    cases h : r.level with
    | zero => simp [scheduleTau]
    | succ k => rw [scheduleTau_eq_pow ctx.D.inp.t (k + 1) (by omega)]; exact pow_le_one₀ ht0.le ht1)
  have hα_pos : 0 < r.rho0 * r.tau := mul_pos hr.hparams.1 hr.hparams.2.2.2.1
  have hαCG : (r.rho0 * r.tau) * (ctx.D.inp.t ^ (5500 : ℕ) / r.rho0) ≤ ctx.D.inp.t ^ (5500 : ℕ) := by
    rw [show (r.rho0 * r.tau) * (ctx.D.inp.t ^ (5500 : ℕ) / r.rho0) = r.tau * ctx.D.inp.t ^ (5500 : ℕ) by field_simp [hr.hparams.1.ne']]
    exact mul_le_of_le_one_left (pow_nonneg ht0.le _) hτ_le1
  have hcnotT : c.1 ∉ r.T_ext := fun hT => by
    rcases Finset.mem_image.mp hT with ⟨w, hw, hweq⟩; exact hcn (Subtype.ext hweq.symm ▸ hw)
  have hcA : c.1 ∈ ctx.D.inp.A0 \ r.T_ext :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp c.2).1).1, hcnotT⟩
  have hyc : r.yCur c.1 = (ctx.D.inp.b_ext c.1 : ℂ) - (ctx.D.inp.t : ℂ) * ctx.D.inp.r_ext c.1 := by
    rw [hr.hy_out c.1 hcnotT]; exact (ctx.D.hr_ext c.1 c.2).2.2
  have hM := hr.regMat_posDef ctx hnd
  have hsc_le : ∀ i, rowScore (cutBoxX ctx.D.inp.Q r.yCur _ _ r.G_full) (weightedGreenCol (cutBoxD ctx.D.inp.Q r.yCur) _ r.G_full)
      r.beta (r.rho0 * r.tau) hM i ≤ 8 * ctx.l := fun i => by
    have h := hr.hP4 (Or.inl hact) i.1; unfold HeatExecCtx.safeRowScore at h; rwa [dite_eq_left hM, dite_eq_left i.2] at h
  have hpkg := (heat_single_step_package ctx.D ctx.ht_ok ctx.hpos r.T_ext hr.hT_sub hr.hT_card r.yCur r.E_cur r.G_full
    (div_nonneg (pow_nonneg ht0.le _) hr.hparams.1.le) hr.hparams.2.2.1 hα_pos hαCG
    hy.2.1 hy.2.2 (hr.hinv hnd).1 (hr.hinv hnd).2.1 (hr.hinv hnd).2.2 (hr.hG_op (Or.inl hact))
    c hcA hyc (hr.hpiv_loc hact c hnp).1 (hr.hP1 (Or.inl hact)) (hr.col_l4_le ctx hact c) hM hsc_le).1 s
  let read' := insert c r.readSet
  let T' : Finset (Torus3D L) := read'.image Subtype.val
  have hT'_eq : T' = insert c.1 r.T_ext := by simp [T', read', RichHeatState.T_ext]
  have hT'_sub : T' ⊆ ctx.D.extCoords := by
    rw [hT'_eq]; exact Finset.insert_subset c.2 hr.hT_sub
  have hT'_card : (T'.card : ℝ) ≤ ctx.D.inp.t ^ (-(1 + ehPar)) := by
    have h1 : T'.card ≤ ctx.N := by
      calc T'.card ≤ read'.card := Finset.card_image_le
        _ ≤ r.readSet.card + 1 := Finset.card_insert_le _ _
        _ ≤ ctx.N := (hr.hcnts hact).1
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.rpow_nonneg ht0.le _))
  have hT'_loc : ∀ x ∈ T', ∃ b ∈ ctx.D.inp.B, (torusL1Dist L x b : ℝ) ≤ ctx.D.inp.t ^ (-4 : ℝ) := fun x hx => by
    rw [hT'_eq] at hx; rcases Finset.mem_insert.mp hx with rfl | hrest
    · exact (hr.hpiv_loc hact c hnp).1
    · exact hr.hT_loc x hrest
  have hy'_out : ∀ x, x ∉ T' → y' x = ctx.D.inp.y0 x := fun x hx => by
    rw [hT'_eq] at hx
    have hne : x ≠ c.1 := fun h => hx (Finset.mem_insert.mpr (Or.inl h))
    have hnt : x ∉ r.T_ext := fun h => hx (Finset.mem_insert.mpr (Or.inr h))
    simp [y', hne, hr.hy_out x hnt]
  have hy'_T : ∀ x ∈ T', ‖y' x‖ ≤ ctx.D.C_in ∧ (y' x).im = 0 := fun x hx => by
    rw [hT'_eq] at hx; rcases Finset.mem_insert.mp hx with rfl | hrest
    · simp only [y', Function.update_self, Complex.ofReal_im, and_true]
      have hmag : heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f ≤ ctx.D.inp.lam := by
        unfold heatTargetMag; rw [Real.sqrt_le_left ctx.D.hlam_pos.le]; linarith [ctx.D.inp.htf_nn]
      have hlam1 : ctx.D.inp.lam ≤ 1 := (ctx.ht_ok.2.1.trans (min_le_left _ _)).trans (by norm_num)
      cases s <;> simp [Complex.norm_real, abs_of_nonneg (heatTargetMag_pos ctx.hpos).le] <;> linarith [ctx.D.hCin_ge1]
    · have hne : x ≠ c.1 := fun h => hcnotT (h ▸ hrest)
      simp only [y', Function.update_of_ne hne]; exact hr.hy_T x hrest
  have hphiMid_lo := ctx.safeScorePhi_ge T' y' G' hr.hparams.2.2.1 hα_pos.le
  have hphiMid_hi := ctx.safeScorePhi_le T' y' G' hr.hparams.2.2.1 hα_pos.le
  have hJ_nn : 0 ≤ (ctx.J_max : ℝ) * ctx.D.inp.t ^ (2400 : ℕ) := by positivity
  set rMid := richStepMid ctx r c s
  have hrev'_sub : rMid.revCenters ⊆ rMid.readSet := by
    change (if heatIsReversal (ctx.D.inp.b_ext c.1) s then insert c r.revCenters else r.revCenters) ⊆ read'
    split_ifs
    · exact Finset.insert_subset_insert c hr.hrev_sub
    · exact hr.hrev_sub.trans (Finset.subset_insert _ _)
  have hdef'_nn : 0 ≤ rMid.primDefectSq := by
    change 0 ≤ if r.isExtra then r.primDefectSq else r.primDefectSq +
      ‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1) (r.G_full (extInQ ctx.D c) (extInQ ctx.D c))‖ ^ 2
    split_ifs; exact hr.hprim_def_nn
    linarith [hr.hprim_def_nn, sq_nonneg ‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1) (r.G_full (extInQ ctx.D c) (extInQ ctx.D c))‖]
  dsimp only [richStepWith]
  by_cases hsp : (projBranchState ctx r).spatialStopTriggered c s = true
  · rw [ite_eq_left hsp]
    refine ⟨{
      hinit_cell := fun _ => hr.hinit_cell hnd, hcell_sub := fun _ => hr.hcell_sub hnd, hcell_len := fun _ => hr.hcell_len hnd
      hlev_lt := hr.hlev_lt, hparams := hr.hparams, hT_sub := hT'_sub, hT_card := hT'_card, hT_loc := hT'_loc
      hy_out := hy'_out, hy_T := hy'_T, hinv := fun _ => ⟨hpkg.2.1, hpkg.2.2.1, hpkg.2.2.2⟩
      hG_op := fun h => by simp at h, hP1 := fun h => by simp at h, hP2 := fun h => by simp at h
      hP4 := fun h => by simp at h, hP4_comp := fun h => by simp at h, hcomp_exit := fun h => by simp at h
      hpiv_loc := fun h => by simp at h, hblock := fun h => by simp at h, hq_loc := fun h => by simp at h
      hcnts := fun h => by simp at h, hphi_lo := hphiMid_lo, hphi_hi := hphiMid_hi, hphi_eq := fun h => by simp at h
      hrev_sub := hrev'_sub, hprim_def_nn := hdef'_nn }, by change ctx.safeScorePhi T' y' G' r.beta (r.rho0 * r.tau) ≤ _; rw [hT'_eq]; linarith only [hJ_nn]⟩
  · rw [ite_eq_right hsp]
    by_cases hnum : richStepNumFailCond ctx rMid
    · rw [ite_eq_left hnum]
      refine ⟨{
        hinit_cell := fun _ => hr.hinit_cell hnd, hcell_sub := fun _ => hr.hcell_sub hnd, hcell_len := fun _ => hr.hcell_len hnd
        hlev_lt := hr.hlev_lt, hparams := hr.hparams, hT_sub := hT'_sub, hT_card := hT'_card, hT_loc := hT'_loc
        hy_out := hy'_out, hy_T := hy'_T, hinv := fun _ => ⟨hpkg.2.1, hpkg.2.2.1, hpkg.2.2.2⟩
        hG_op := fun h => by simp at h, hP1 := fun h => by simp at h, hP2 := fun h => by simp at h
        hP4 := fun h => by simp at h, hP4_comp := fun h => by simp at h, hcomp_exit := fun h => by simp at h
        hpiv_loc := fun h => by simp at h, hblock := fun h => by simp at h, hq_loc := fun h => by simp at h
        hcnts := fun h => by simp at h, hphi_lo := hphiMid_lo, hphi_hi := hphiMid_hi, hphi_eq := fun h => by simp at h
        hrev_sub := hrev'_sub, hprim_def_nn := hdef'_nn }, by change ctx.safeScorePhi T' y' G' r.beta (r.rho0 * r.tau) ≤ _; rw [hT'_eq]; linarith only [hJ_nn]⟩
    · rw [ite_eq_right hnum]
      unfold richStepNumFailCond at hnum; push Not at hnum
      obtain ⟨hcnt_ok, hP1b, hP2b, hP4b, hcard_lt⟩ := hnum
      have hP1' : ∀ i j : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ heatNearSet ctx.D.inp → j.1 ∈ heatNearSet ctx.D.inp →
          (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * ‖G' i j‖ ≤ 2 * ctx.D.inp.A_bound := by
        have ht : checkP1 ctx G' = true := Bool.eq_true_of_not_eq_false hP1b
        exact checkP1_le ctx ht
      have hP2' : ∀ i : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ heatNearSet ctx.D.inp →
          lpNorm4 (rMid.frozenRow ctx i) ≤ 2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4) := by
        have ht : checkP2 ctx rMid = true := Bool.eq_true_of_not_eq_false hP2b
        exact checkP2_le ctx ht
      have hP4' : ∀ i : {w // w ∈ ctx.D.inp.Q}, ctx.safeRowScore T' y' G' r.beta (r.rho0 * r.tau) i ≤ 8 * ctx.l := by
        have ht : checkP4 ctx T' y' G' r.beta (r.rho0 * r.tau) = true := Bool.eq_true_of_not_eq_false hP4b
        exact checkP4_le ctx ht
      obtain ⟨idx0, hidx0⟩ := hr.hinit_cell hnd
      have hic := ctx.initCells_spec.1 idx0 _ hidx0
      have hcs := hr.hcell_sub hnd
      obtain ⟨C_G0, hCG0_nn, hρC0, hG0_op⟩ := hic.2.2.2.2.2.2.1
      have hG'_inv : G' = (cutSchrodingerMat L ctx.D.inp.Q y' r.E_cur)⁻¹ := (Matrix.inv_eq_right_inv hpkg.2.1).symm
      have hG'_op : OpNormLe G' (ctx.D.inp.t ^ (5500 : ℕ) / r.rho0) := by
        have hEc_init : r.E_cur ∈ Set.Icc r.initLo r.initHi := ⟨hcs.1.trans hcs.2.2.2.2.1, hcs.2.2.2.2.2.trans hcs.2.2.1⟩
        have hwd := heat_cutBox_woodbury_motion ctx.D ctx.ht_ok T' hT'_sub hT'_card hT'_loc y'
          hy'_out (fun x hx => (hy'_T x hx).1) (fun x hx => (hy'_T x hx).2)
          hic.1 hic.2.2.1 hic.2.2.2.1 hic.2.2.2.2.1 hCG0_nn hρC0 hG0_op hic.2.2.2.2.2.2.2
          hEc_init hEc_init (hG'_inv ▸ hP1')
        exact hG'_inv.symm ▸ hwd.2.2.2.2.2.2.1
      have hhop := he3_hop_dist_le ctx.D.hcD_pos ctx.D.hCin_ge1 ctx.D.inp.hA_ge1 ht0 ctx.ht_ok
      set isRev := heatIsReversal (ctx.D.inp.b_ext c.1) s
      set rev' := if isRev then insert c r.revCenters else r.revCenters
      set blockRevs' := if ctx.D.inp.t ^ aPar < ctx.D.inp.lam ∧ isRev = true then insert c r.blockRevs else r.blockRevs
      set hopDepth : ℕ := if r.isExtra then (match r.queue with | [] => 0 | (_, d) :: _ => d) else 0
      set qTail : List ({x // x ∈ ctx.D.extCoords} × ℕ) := if r.isExtra then r.queue.tail else r.queue
      set addedQ : List ({x // x ∈ ctx.D.extCoords} × ℕ) :=
        if ctx.D.inp.t ^ aPar < ctx.D.inp.lam ∧ isRev = true then
          (ctx.extCoordList.filter fun w =>
            decide (w ∉ read' ∧ (torusL1Dist L w.1 c.1 : ℝ) ≤ (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ))).map
            fun w => (w, hopDepth + 1)
        else []
      set q' := qTail ++ addedQ
      have hsp_not : ¬ (ctx.D.inp.t ^ aPar < ctx.D.inp.lam ∧ ∃ center ∈ ctx.D.inp.Q,
          ctx.D.inp.B0 < (rev'.filter fun w => (torusL1Dist L w.1 center : ℝ) ≤ 10 * ctx.D.inp.t ^ (-chiPar)).card) := by
        intro hbad; apply hsp; unfold HeatBranchState.spatialStopTriggered projBranchState; exact decide_eq_true hbad
      have hblock_new : blockRevs' ⊆ rev' ∧ blockRevs'.card ≤ ctx.D.inp.B0 ∧
          (∀ w ∈ blockRevs', (torusL1Dist L w.1 r.blockOrigin : ℝ) ≤ (blockRevs'.card : ℝ) * (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ)) ∧
          (blockRevs'.Nonempty ∨ q' ≠ [] →
            r.blockOrigin ∈ ctx.D.inp.Q ∧ ∃ b ∈ ctx.D.inp.B, (torusL1Dist L r.blockOrigin b : ℝ) ≤ (1 / 2 : ℝ) * ctx.D.inp.t ^ (-4 : ℝ)) ∧
          (∀ e ∈ q', e.2 ≤ blockRevs'.card ∧ (∃ b ∈ ctx.D.inp.B, (torusL1Dist L e.1.1 b : ℝ) ≤ ctx.D.inp.t ^ (-4 : ℝ)) ∧
            (torusL1Dist L e.1.1 r.blockOrigin : ℝ) ≤ (e.2 : ℝ) * (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ)) := by
        have hbl := hr.hblock hact
        have hqTail_sub : ∀ e ∈ qTail, e ∈ r.queue := fun e he => by
          dsimp only [qTail] at he; split_ifs at he
          · exact List.mem_of_mem_tail he
          · exact he
        by_cases hlateRev : ctx.D.inp.t ^ aPar < ctx.D.inp.lam ∧ isRev = true
        · have hbr'_eq : blockRevs' = insert c r.blockRevs := ite_eq_left hlateRev
          have hrev'_eq : rev' = insert c r.revCenters := ite_eq_left hlateRev.2
          have hc_not_br : c ∉ r.blockRevs := fun h => hcn (hr.hrev_sub (hbl.1 h))
          have hbr'_card : blockRevs'.card = r.blockRevs.card + 1 := by rw [hbr'_eq, Finset.card_insert_of_notMem hc_not_br]
          have horig : r.blockOrigin ∈ ctx.D.inp.Q ∧
              ∃ b ∈ ctx.D.inp.B, (torusL1Dist L r.blockOrigin b : ℝ) ≤ (1 / 2 : ℝ) * ctx.D.inp.t ^ (-4 : ℝ) := by
            cases hex : r.isExtra with
            | false =>
              have hp := (hr.hpiv_loc hact c hnp).2.1 hex
              rw [hp.1]; exact ⟨(extInQ ctx.D c).2, hp.2.2.2.1⟩
            | true =>
              obtain ⟨d, hqeq, _⟩ := (hr.hpiv_loc hact c hnp).2.2 hex
              exact hbl.2.2.2 (Or.inr fun hnil => by rw [hnil] at hqeq; simp at hqeq)
          have hhop_le : hopDepth ≤ r.blockRevs.card ∧ (torusL1Dist L c.1 r.blockOrigin : ℝ) ≤ (hopDepth : ℝ) * (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ) := by
            cases hex : r.isExtra with
            | false =>
              have hp := (hr.hpiv_loc hact c hnp).2.1 hex
              simp only [hopDepth, hex, Bool.false_eq_true, ↓reduceIte, hp.1, torusL1Dist_self, Nat.cast_zero, zero_mul]
              exact ⟨Nat.zero_le _, le_rfl⟩
            | true =>
              obtain ⟨d, hqeq, hdle⟩ := (hr.hpiv_loc hact c hnp).2.2 hex
              have hmem : (c, d) ∈ r.queue := by rw [← hqeq]; exact List.mem_cons_self
              have hql := hr.hq_loc hact (c, d) hmem
              have hhd : hopDepth = d := by dsimp only [hopDepth]; rw [ite_eq_left hex, ← hqeq]
              rw [hhd]; exact ⟨hdle, hql.2.2⟩
          have hdist_br' : ∀ w ∈ blockRevs', (torusL1Dist L w.1 r.blockOrigin : ℝ) ≤ (r.blockRevs.card : ℝ) * (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ) := fun w hw => by
            rw [hbr'_eq] at hw; rcases Finset.mem_insert.mp hw with rfl | hrest
            · exact hhop_le.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hhop_le.1) (Nat.cast_nonneg _))
            · exact hbl.2.2.1 w hrest
          have hbr'_sub : blockRevs' ⊆ rev' := by rw [hbr'_eq, hrev'_eq]; exact Finset.insert_subset_insert c hbl.1
          have hbr'_filt : blockRevs' ⊆ rev'.filter fun w => (torusL1Dist L w.1 r.blockOrigin : ℝ) ≤ 10 * ctx.D.inp.t ^ (-chiPar) := fun w hw => by
            refine Finset.mem_filter.mpr ⟨hbr'_sub hw, (hdist_br' w hw).trans ?_⟩
            have h1 : (r.blockRevs.card : ℝ) ≤ ((ctx.D.inp.B0 + 1 : ℕ) : ℝ) := by exact_mod_cast (hbl.2.1.trans (Nat.le_succ _))
            exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans hhop.1
          have hbr'_leB : blockRevs'.card ≤ ctx.D.inp.B0 := by
            by_contra hgt; push Not at hgt
            exact hsp_not ⟨hlateRev.1, r.blockOrigin, horig.1, hgt.trans_le (Finset.card_le_card hbr'_filt)⟩
          refine ⟨hbr'_sub, hbr'_leB, fun w hw => (hdist_br' w hw).trans (mul_le_mul_of_nonneg_right
              (by rw [hbr'_card]; exact_mod_cast Nat.le_succ _) (Nat.cast_nonneg _)), fun _ => horig, fun e he => ?_⟩
          rcases List.mem_append.mp he with het | hea
          · have hql := hr.hq_loc hact e (hqTail_sub e het)
            exact ⟨hql.1.trans (by omega), hql.2.1, hql.2.2⟩
          · dsimp only [addedQ] at hea; rw [ite_eq_left hlateRev, List.mem_map] at hea
            rcases hea with ⟨w, hw, rfl⟩
            have hwf := of_decide_eq_true (List.mem_filter.mp hw).2
            have hd_le : hopDepth + 1 ≤ blockRevs'.card := by rw [hbr'_card]; omega
            have hdist_orig : (torusL1Dist L w.1 r.blockOrigin : ℝ) ≤ ((hopDepth + 1 : ℕ) : ℝ) * (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ) := by
              have htri : (torusL1Dist L w.1 r.blockOrigin : ℝ) ≤ (torusL1Dist L w.1 c.1 : ℝ) + (torusL1Dist L c.1 r.blockOrigin : ℝ) := by
                exact_mod_cast torusL1Dist_triangle L w.1 c.1 r.blockOrigin
              push_cast; linarith [htri, hwf.2, hhop_le.2]
            rcases horig.2 with ⟨b, hbB, hbo⟩
            have hdist_B : (torusL1Dist L w.1 b : ℝ) ≤ ctx.D.inp.t ^ (-4 : ℝ) := by
              have htri : (torusL1Dist L w.1 b : ℝ) ≤ (torusL1Dist L w.1 r.blockOrigin : ℝ) + (torusL1Dist L r.blockOrigin b : ℝ) := by
                exact_mod_cast torusL1Dist_triangle L w.1 r.blockOrigin b
              have hleB : ((hopDepth + 1 : ℕ) : ℝ) ≤ ((ctx.D.inp.B0 + 1 : ℕ) : ℝ) := by exact_mod_cast (hd_le.trans (hbr'_leB.trans (Nat.le_succ _)))
              have h1 := hdist_orig.trans ((mul_le_mul_of_nonneg_right hleB (Nat.cast_nonneg _)).trans hhop.2)
              linarith [htri, h1, hbo]
            exact ⟨hd_le, ⟨b, hbB, hdist_B⟩, hdist_orig⟩
        · have hbr'_eq : blockRevs' = r.blockRevs := ite_eq_right hlateRev
          have hadd_eq : addedQ = [] := ite_eq_right hlateRev
          have hq'_eq : q' = qTail := by simp [q', hadd_eq]
          have hbr'_sub : blockRevs' ⊆ rev' := by
            rw [hbr'_eq]; dsimp only [rev']; split_ifs
            · exact hbl.1.trans (Finset.subset_insert _ _)
            · exact hbl.1
          refine ⟨hbr'_sub, hbr'_eq ▸ hbl.2.1, by rw [hbr'_eq]; exact hbl.2.2.1, fun hne => ?_, fun e he => ?_⟩
          · rw [hbr'_eq, hq'_eq] at hne
            exact hbl.2.2.2 (hne.imp id fun hqne => fun hnil => hqne (by simp [qTail, hnil]))
          · rw [hbr'_eq]; rw [hq'_eq] at he; exact hr.hq_loc hact e (hqTail_sub e he)
      cases hpop : popUnreadQueue ctx rMid.readSet rMid.queue with
      | some p =>
        rcases p with ⟨⟨xNext, dNext⟩, qRest⟩
        have hp := popUnreadQueue_spec ctx rMid.readSet rMid.queue (xNext, dNext) qRest hpop
        have hlate : ctx.D.inp.t ^ aPar < ctx.D.inp.lam := by
          by_contra hnl
          have hnil_q : q' = [] := by
            have h1 := (hr.hcnts hact).2.2 hnl
            have h2 : r.queue = [] := ((hr.hpiv_loc hact c hnp).2.1 h1.2).2.1
            have h3 : addedQ = [] := ite_eq_right fun h => hnl h.1
            simp [q', qTail, h1.2, h2, h3]
          have hm : (xNext, dNext) ∈ q' := hp.2.1
          rw [hnil_q] at hm; simp at hm
        refine ⟨{
          hinit_cell := fun _ => hr.hinit_cell hnd, hcell_sub := fun _ => hr.hcell_sub hnd, hcell_len := fun _ => hr.hcell_len hnd
          hlev_lt := hr.hlev_lt, hparams := hr.hparams, hT_sub := hT'_sub, hT_card := hT'_card, hT_loc := hT'_loc
          hy_out := hy'_out, hy_T := hy'_T, hinv := fun _ => ⟨hpkg.2.1, hpkg.2.2.1, hpkg.2.2.2⟩
          hG_op := fun _ => hG'_op, hP1 := fun _ => hP1', hP2 := fun _ => hP2', hP4 := fun _ => hP4'
          hP4_comp := fun h => by simp at h, hcomp_exit := fun h => by simp at h
          hpiv_loc := fun _ x hx => by
            simp only [Option.some.injEq] at hx; subst hx
            have hmem := hblock_new.2.2.2.2 (xNext, dNext) hp.2.1
            exact ⟨hmem.2.1, fun h => by simp at h, fun _ => ⟨dNext, rfl, hmem.1⟩⟩
          hblock := fun _ => ⟨hblock_new.1, hblock_new.2.1, hblock_new.2.2.1, fun _ =>
            hblock_new.2.2.2.1 (Or.inr fun hnil => by have : (xNext, dNext) ∈ q' := hp.2.1; rw [hnil] at this; simp at this)⟩
          hq_loc := fun _ e he => by
            rcases List.mem_cons.mp he with rfl | hrest
            · exact hblock_new.2.2.2.2 _ hp.2.1
            · exact hblock_new.2.2.2.2 e (hp.2.2 e hrest)
          hcnts := fun _ => ⟨hcard_lt, fun hl => hcnt_ok hl, fun hnl => absurd hlate hnl⟩
          hphi_lo := hphiMid_lo, hphi_hi := hphiMid_hi, hphi_eq := fun _ => rfl
          hrev_sub := hrev'_sub, hprim_def_nn := hdef'_nn }, by change ctx.safeScorePhi T' y' G' r.beta (r.rho0 * r.tau) ≤ _; rw [hT'_eq]; linarith only [hJ_nn]⟩
      | none =>
        let rBase : RichHeatState ctx := { rMid with status := .active, queue := [], blockRevs := ∅ }
        have hrBase : RichInvariant ctx rBase :=
          { hinit_cell := fun _ => hr.hinit_cell hnd, hcell_sub := fun _ => hr.hcell_sub hnd, hcell_len := fun _ => hr.hcell_len hnd
            hlev_lt := hr.hlev_lt, hparams := hr.hparams, hT_sub := hT'_sub, hT_card := hT'_card, hT_loc := hT'_loc
            hy_out := hy'_out, hy_T := hy'_T, hinv := fun _ => ⟨hpkg.2.1, hpkg.2.2.1, hpkg.2.2.2⟩
            hG_op := fun _ => hG'_op, hP1 := fun _ => hP1', hP2 := fun _ => hP2', hP4 := fun _ => hP4'
            hP4_comp := fun h => by simp [rBase] at h, hcomp_exit := fun h => by simp [rBase] at h
            hpiv_loc := fun _ _ h => by simp [rBase, rMid, richStepMid] at h
            hblock := fun _ => ⟨Finset.empty_subset _, Nat.zero_le _, by simp [rBase], by simp [rBase]⟩
            hq_loc := fun _ _ h => by simp [rBase] at h
            hcnts := fun _ => ⟨hcard_lt, fun hl => hcnt_ok hl,
              fun hnl => by have h1 := (hr.hcnts hact).2.2 hnl; simp [rBase, rMid, richStepMid, h1.1, h1.2]⟩
            hphi_lo := hphiMid_lo, hphi_hi := hphiMid_hi, hphi_eq := fun _ => rfl
            hrev_sub := hrev'_sub, hprim_def_nn := hdef'_nn }
        obtain ⟨hinv', hphi'⟩ := advanceLevels_invariant ctx a (ctx.J_max - rMid.level) rBase hrBase rfl rfl rfl (by change r.level + (ctx.J_max - r.level) = ctx.J_max; have := hr.hlev_lt; omega)
        refine ⟨hinv', hphi'.trans ?_⟩
        have hle : ((ctx.J_max - rMid.level : ℕ) : ℝ) ≤ (ctx.J_max : ℝ) := by exact_mod_cast Nat.sub_le _ _
        change ctx.safeScorePhi T' y' G' r.beta (r.rho0 * r.tau) + ((ctx.J_max - rMid.level : ℕ) : ℝ) * ctx.D.inp.t ^ (2400 : ℕ) ≤ _
        rw [hT'_eq]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (pow_nonneg ht0.le _))

/-- `RichInvariant` holds at EVERY step `k : ℕ` and EVERY `ω` along `richRun`. -/
theorem richRun_invariant (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max) :
    ∀ (k : ℕ) (ω : {x // x ∈ ctx.D.extCoords} → Bool), RichInvariant ctx (richRun ctx a k ω) := by
  intro k; induction k with
  | zero => intro ω; exact richInit_invariant ctx a
  | succ k ih =>
    intro ω; have hr := ih ω; dsimp only [richRun]; split_ifs with hact
    · cases hnp : (richRun ctx a k ω).nextPivot with
      | none => exact hr
      | some c =>
        have hcn : c ∉ (richRun ctx a k ω).readSet := ((richRun_basic ctx a k ω).1 c hnp).2
        exact (richStepWith_invariant ctx a _ hr hact c hnp hcn (ω c)).1
    · exact hr

end ConcreteHeatStateMachine

end

end Anderson3D.HeatExec
