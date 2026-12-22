import Anderson3D.ReplayDAG
import Anderson3D.StageTransition
import Anderson3D.AdaptiveHeatClearing
import Anderson3D.StageState
import Anderson3D.HeatScores
import Anderson3D.HeatDynamics
import Mathlib.Topology.Order.IntermediateValue

/-!
# Concrete Adaptive Heat Clearing Execution & `HeatProcessExecContract` (Part B)

Unconditional Lean 4.35.0-rc3 instantiation of M3 (`AdaptiveHeatClearing`) and M4
(`StageTransition`) completing Part B (`ReplayDAG.HeatProcessExecContract`) for the
3D Anderson–Bernoulli Purely Absolutely Continuous Spectrum formalization:

1. **Section 1 — Cut-Box Entry Transfer & Concrete `HeatEntryData`**:
   Constructs `mkHeatEntryData` directly from `StageTrans.mkHeatBoxInput` on a legal entering
   state family `st_pre1` over an open entering cell `(E_lo, E_hi) ⊆ (P.u, P.v)`, proving
   cut-box exponential active decay (`ResetGeom.exp_active_tail_bound`) and `< t^{4950}` entry
   row transfer (`StageTrans.clearingCutBox_entry_and_prefix_transfer`).
2. **Section 2 — Concrete Adaptive Heat Process (`mkConcreteHeatProc`), All 28 Branch Hypotheses
   & `TotalNumFail` Cover**:
   Constructs the rich deterministic+adaptive state machine (`RichHeatState` projected onto
   `AdaptiveHeat.HeatBranchState` via `AdaptiveHeat.mkHeatBranchProcess`), continuous ridge
   descent, pole-avoidance checkpoint subdivision, all 7 Pinelis/Lyapunov channel observables,
   and discharges all 28 branch hypotheses and `hcover` of
   `AdaptiveHeat.adaptive_heat_clearing_master_theorem`.
3. **Section 3 — Concrete Cell Reconstruction & `HeatClearingSuccessBounds` Discharge**:
   Reconstructs `(T_ext, y_pre, vB_tor, ΔG₀, ΔG, G_pre, G_sharp)` on every non-failed completed
   cell and discharges all 30 cell hypotheses of
   `AdaptiveHeat.completed_cell_satisfies_HeatClearingSuccessBounds`.
4. **Section 4 — Exact Suffix-Flip Coupling & `ReplayDAG.HeatProcessExecContract` Constructor**:
   Proves the exact pushforward identity from `Multiscale.fullProductSpace` conditioned on any
   unread-future-disjoint past cylinder to `AdaptiveHeat.heatExtProductSpace`, and packages
   `mkHeatProcessExecContract`.

No `sorry`, no extra hypotheses, no custom axioms.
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
## Section 1: Cut-Box Radii, Exponential Active Tail, `t^{4950}` Entry Transfer &
Concrete `AdaptiveHeat.HeatEntryData`
================================================================================
-/

section HeatEntryConstruction

/-- Component connection radius `R_conn = ⌊t^{-8}⌋`. -/
def clearingRConn (t : ℝ) : ℕ := Nat.floor (t ^ (-8 : ℝ))

/-- Inner neighborhood radius `R_inner = ⌈8 t^{-4}⌉`. -/
def clearingRInner (t : ℝ) : ℕ := Nat.ceil (8 * t ^ (-4 : ℝ))

/-- Enlarged zero-class padding radius `R_pad = R_inner + ⌊2 (C_met t^{-1.03})⌋`. -/
def clearingRPad (P : ScaleParams) (t : ℝ) : ℕ :=
  clearingRInner t + Nat.floor (2 * (P.C_met * t ^ (-(103 / 100 : ℝ))))

/-- Uniform cut-box lower damping constant `c_D = c_r / 2` depending only on `P`. -/
def heatEntryCD (P : ScaleParams) : ℝ := P.c_r / 2

/-- Uniform cut-box entry envelope `C_in` depending only on `P`. -/
def heatEntryCin (P : ScaleParams) : ℝ :=
  max 12 (max (P.M_aux + 2 * P.C_r) (P.σ + 1))

/-- Uniform cut-box initial passive cap `A_bound` depending only on `P`. -/
def heatEntryABound (P : ScaleParams) : ℝ :=
  max 1 (max (3 * (P.C_sp / P.c_A) + P.C_r / (P.c_A * min 1 P.c_ell) + 2)
    (2 / P.c_A + 2 * (P.C_r / (P.c_A * min 1 P.c_ell)) + 2))

lemma heatEntryCD_pos (P : ScaleParams) : 0 < heatEntryCD P :=
  half_pos P.hcr_pos

lemma heatEntryCD_le_Cin (P : ScaleParams) : heatEntryCD P ≤ heatEntryCin P := by
  have h1 : P.c_r / 2 ≤ P.M_aux + 2 * P.C_r := by linarith [P.hcr_pos, P.hcr_le, P.hMaux_pos]
  exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))

lemma one_le_heatEntryCin (P : ScaleParams) : 1 ≤ heatEntryCin P :=
  (by norm_num : (1 : ℝ) ≤ 12).trans (le_max_left _ _)

lemma one_le_heatEntryABound (P : ScaleParams) : 1 ≤ heatEntryABound P :=
  le_max_left _ _

/-- Exact identification between `ResetGeom.cutSchrodingerMat` and the `submat` cut operator
used by `StageTrans.clearingCutBox_entry_and_prefix_transfer`. -/
lemma cutSchrodingerMat_eq_submat_storedDiag {L : ℕ} [NeZero L] (hL3 : 3 ≤ L)
    (Q : Finset (Torus3D L)) (y : Torus3D L → ℂ) (E : ℝ) :
    cutSchrodingerMat L Q y E =
      Traces.submat ((-Operator.torusAdj3D L) - (E : ℂ) • 1 - Matrix.diagonal (fun k => -y k)) Q Q := by
  ext u v
  simp only [cutSchrodingerMat, Traces.submat, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.diagonal_apply,
    StageState.torusAdj3D_eq_torusAdjMat L hL3, torusAdjMat]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, torusAdj, torusL1Dist_self, zero_ne_one]
    ring
  · have h1 : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
    simp only [huv, h1, ↓reduceIte]
    by_cases hadj : torusAdj L u.1 v.1 <;> simp [hadj]

/-- Hermitian adjacency block on a cut box `Q`. -/
private def cutNegAdjMat {L : ℕ} [NeZero L] (Q : Finset (Torus3D L)) :
    Matrix {k // k ∈ Q} {k // k ∈ Q} ℂ :=
  Traces.submat (-Operator.torusAdj3D L) Q Q

private lemma cutNegAdjMat_props {L : ℕ} [NeZero L] (hL3 : 3 ≤ L) (Q : Finset (Torus3D L)) :
    (cutNegAdjMat Q).IsHermitian ∧
    (∀ u v : {k // k ∈ Q}, ‖cutNegAdjMat Q u v‖ ≤ 1) ∧
    (∀ u v : {k // k ∈ Q}, cutNegAdjMat Q u v ≠ 0 ↔ torusAdj L u.1 v.1) ∧
    (∀ u : {k // k ∈ Q}, (Finset.univ.filter (fun v => cutNegAdjMat Q u v ≠ 0)).card ≤ 6) ∧
    (∀ v : {k // k ∈ Q}, (Finset.univ.filter (fun u => cutNegAdjMat Q u v ≠ 0)).card ≤ 6) := by
  have hH_entry : ∀ u v : {k // k ∈ Q},
      cutNegAdjMat Q u v = -(if torusAdj L u.1 v.1 then (1 : ℂ) else 0) := fun u v => by
    simp [cutNegAdjMat, Traces.submat, StageState.torusAdj3D_eq_torusAdjMat L hL3, torusAdjMat]
  have hHerm : (cutNegAdjMat Q).IsHermitian := by
    ext u v
    simp only [Matrix.conjTranspose_apply, hH_entry, torusAdj_comm L v.1 u.1]
    by_cases h : torusAdj L u.1 v.1 <;> simp [h]
  have hle1 : ∀ u v : {k // k ∈ Q}, ‖cutNegAdjMat Q u v‖ ≤ 1 := fun u v => by
    rw [hH_entry]; by_cases h : torusAdj L u.1 v.1 <;> simp [h]
  have hnz : ∀ u v : {k // k ∈ Q}, cutNegAdjMat Q u v ≠ 0 ↔ torusAdj L u.1 v.1 := fun u v => by
    rw [hH_entry]; by_cases h : torusAdj L u.1 v.1 <;> simp [h]
  have hdeg_r : ∀ u : {k // k ∈ Q},
      (Finset.univ.filter (fun v => cutNegAdjMat Q u v ≠ 0)).card ≤ 6 := fun u => by
    have hsub : (Finset.univ.filter (fun v : {k // k ∈ Q} => cutNegAdjMat Q u v ≠ 0)).image Subtype.val ⊆
        Finset.univ.image (fun k : Fin 6 => torusStep L u.1 k) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      obtain ⟨k, hk⟩ := (torusAdj_iff_exists_step hL3 u.1 v.1).mp ((hnz u v).mp (Finset.mem_filter.mp hv).2)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩
    calc (Finset.univ.filter (fun v : {k // k ∈ Q} => cutNegAdjMat Q u v ≠ 0)).card
        = ((Finset.univ.filter (fun v : {k // k ∈ Q} => cutNegAdjMat Q u v ≠ 0)).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (Finset.univ.image (fun k : Fin 6 => torusStep L u.1 k)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin 6)).card := Finset.card_image_le
      _ = 6 := by simp
  have hdeg_c : ∀ v : {k // k ∈ Q},
      (Finset.univ.filter (fun u => cutNegAdjMat Q u v ≠ 0)).card ≤ 6 := fun v => by
    have heq : Finset.univ.filter (fun u : {k // k ∈ Q} => cutNegAdjMat Q u v ≠ 0) =
        Finset.univ.filter (fun u : {k // k ∈ Q} => cutNegAdjMat Q v u ≠ 0) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnz, torusAdj_comm]
    rw [heq]; exact hdeg_r v
  exact ⟨hHerm, hle1, hnz, hdeg_r, hdeg_c⟩

/-- **Cut-Box Exponential Active Tail & Active Row Norm (`ResetGeom.exp_active_tail_bound`)**:
On `Q = clearingCutBox`, the stored cut-box resolvent `RHat = (cutSchrodingerMat Q st.storedDiag E)⁻¹`
satisfies the exact `α = t (c_r / 2) / 24` exponential active decay required by
`StageTrans.clearingCutBox_entry_and_prefix_transfer` and has active-row `ℓ²`-norm `≤ (t (c_r / 2))⁻¹`. -/
theorem clearingCutBox_exp_active_tail (P : ScaleParams) (H : HorizonConfig P)
    (η : Torus3D H.L → Bool) (st : GlobalStageState H.L) (hleg : LegalStageBoundary P H η st)
    (B : Finset (Torus3D H.L)) (R_inner : ℕ)
    (hL_met : 4 * (Nat.ceil (2 * (P.C_met * st.t ^ (-(103 / 100 : ℝ)))) + 2) + 2 < H.L)
    (hprec_half : st.t ^ (5000 : ℕ) ≤ P.c_r / 2)
    (hct12 : st.t * (P.c_r / 2) ≤ 12) :
    let Q := clearingCutBox H.L st.terminalSet B R_inner
    let RHat := (cutSchrodingerMat H.L Q st.storedDiag st.E)⁻¹
    let α : ℝ := st.t * (P.c_r / 2) / 24
    cutSchrodingerMat H.L Q st.storedDiag st.E * RHat = 1 ∧
    RHat * cutSchrodingerMat H.L Q st.storedDiag st.E = 1 ∧
    (∀ i : {k // k ∈ Q},
      Traces.vecNorm (fun k : {u // u ∈ Q ∩ st.activeSet} =>
        (Real.exp (α * collapsedDist H.L st.terminalSet i.1 k.1) : ℂ) *
          RHat i ⟨k.1, (Finset.mem_inter.mp k.2).1⟩) ≤
      2 * Traces.vecNorm (fun k : {u // u ∈ Q ∩ st.activeSet} =>
        RHat i ⟨k.1, (Finset.mem_inter.mp k.2).1⟩)) ∧
    (∀ i : {k // k ∈ Q}, i.1 ∈ st.activeSet →
      let RHatExt : Torus3D H.L → ℂ := fun j => if hj : j ∈ Q then RHat i ⟨j, hj⟩ else 0
      Traces.vecNorm (fun j : {u // u ∈ st.activeSet} => RHatExt j.1) ≤
        (st.t * (P.c_r / 2))⁻¹) := by
  intro Q RHat α
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  have ht_pos : 0 < st.t := hleg.t_eq ▸ H.clock_pos st.stage
  have hcD_pos : 0 < P.c_r / 2 := half_pos P.hcr_pos
  have hct_pos : 0 < st.t * (P.c_r / 2) := mul_pos ht_pos hcD_pos
  have hunit : IsUnit (cutSchrodingerMat H.L Q st.storedDiag st.E).det :=
    clearingCutBox_invertible P H η st hleg B R_inner hL_met (by linarith [P.hcr_pos])
  have hMR : cutSchrodingerMat H.L Q st.storedDiag st.E * RHat = 1 := Matrix.mul_nonsing_inv _ hunit
  have hRM : RHat * cutSchrodingerMat H.L Q st.storedDiag st.E = 1 := Matrix.nonsing_inv_mul _ hunit
  let H₀ := cutNegAdjMat Q
  let d : {k // k ∈ Q} → ℂ := fun k => -st.storedDiag k.1
  let A_Q : Finset {k // k ∈ Q} := Finset.univ.filter fun k => k.1 ∈ st.activeSet
  have hM_eq : H₀ - (st.E : ℂ) • 1 - Matrix.diagonal d = cutSchrodingerMat H.L Q st.storedDiag st.E := by
    rw [cutSchrodingerMat_eq_submat_storedDiag hL3 Q st.storedDiag st.E]
    ext u v
    simp only [H₀, cutNegAdjMat, d, Traces.submat, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases huv : u = v
    · subst huv; simp
    · have h1 : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
      simp [huv, h1]
  have hM_R : (H₀ - (st.E : ℂ) • 1 - Matrix.diagonal d) * RHat = 1 := hM_eq.symm ▸ hMR
  have hR_M : RHat * (H₀ - (st.E : ℂ) • 1 - Matrix.diagonal d) = 1 := hM_eq.symm ▸ hRM
  have hRHat_sym : RHatᵀ = RHat := by
    have hcut_sym : (cutSchrodingerMat H.L Q st.storedDiag st.E)ᵀ =
        cutSchrodingerMat H.L Q st.storedDiag st.E := by
      ext u v
      simp only [Matrix.transpose_apply, cutSchrodingerMat, torusAdj_comm]
      by_cases huv : u = v
      · subst huv; simp
      · have hvu : v ≠ u := Ne.symm huv; simp [huv, hvu]
    have h1 : RHatᵀ * cutSchrodingerMat H.L Q st.storedDiag st.E = 1 := by
      calc RHatᵀ * cutSchrodingerMat H.L Q st.storedDiag st.E
          = RHatᵀ * (cutSchrodingerMat H.L Q st.storedDiag st.E)ᵀ := by rw [hcut_sym]
        _ = (cutSchrodingerMat H.L Q st.storedDiag st.E * RHat)ᵀ := (Matrix.transpose_mul _ _).symm
        _ = (1 : Matrix _ _ ℂ)ᵀ := by rw [hMR]
        _ = 1 := Matrix.transpose_one
    calc RHatᵀ = RHatᵀ * (cutSchrodingerMat H.L Q st.storedDiag st.E * RHat) := by rw [hMR, Matrix.mul_one]
      _ = (RHatᵀ * cutSchrodingerMat H.L Q st.storedDiag st.E) * RHat := by rw [Matrix.mul_assoc]
      _ = RHat := by rw [h1, Matrix.one_mul]
  have hd_A : ∀ k ∈ A_Q, st.t * (P.c_r / 2) ≤ (d k).im := fun k hk => by
    have hkA : k.1 ∈ st.activeSet := (Finset.mem_filter.mp hk).2
    have hne : (st.site k.1).kind ≠ .terminal := (Finset.mem_filter.mp hkA).2
    have hdiff := (abs_le.mp ((Complex.abs_im_le_norm _).trans (hleg.stored_prec k.1 hkA))).1
    simp only [Complex.sub_im] at hdiff
    have hrim : P.c_r / 2 ≤ (st.site k.1).rStored.im := by linarith [(hleg.r_bounds k.1 hkA).1, hprec_half]
    simp only [d, GlobalStageState.storedDiag]
    cases hkind : (st.site k.1).kind
    · simp only [Complex.neg_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, zero_mul, add_zero, zero_sub, neg_neg]
      exact mul_le_mul_of_nonneg_left hrim ht_pos.le
    · simp only [Complex.neg_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, zero_mul, add_zero, zero_sub, neg_neg]
      exact mul_le_mul_of_nonneg_left hrim ht_pos.le
    · exact absurd hkind hne
  have hd_nn : ∀ k : {u // u ∈ Q}, 0 ≤ (d k).im := fun k => by
    by_cases hkA : k.1 ∈ st.activeSet
    · exact hct_pos.le.trans (hd_A k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkA⟩))
    · have hkT : (st.site k.1).kind = .terminal := by
        by_contra hne; exact hkA (Finset.mem_filter.mpr ⟨Finset.mem_univ k.1, hne⟩)
      simp [d, GlobalStageState.storedDiag, hkT]
  obtain ⟨hHerm, hle1, hnz, hdeg_r, hdeg_c⟩ := cutNegAdjMat_props hL3 Q
  refine ⟨hMR, hRM, ?_, ?_⟩
  · intro i
    have htail := (exp_active_tail_bound hHerm st.E A_Q hct_pos hct12 hd_nn hd_A hM_R hR_M
      hdeg_r hdeg_c hle1 (fun k => collapsedDist H.L st.terminalSet i.1 k.1)
      (fun u v huv huA hvA => by
        have hadj := (hnz u v).mp huv
        have hlip := abs_collapsedDist_sub_le_of_adj hL3 st.terminalSet i.1 hadj
        have huT : u.1 ∉ st.terminalSet := by
          rw [st.terminalSet_eq_compl_activeSet]; exact fun h => Finset.mem_compl.mp h (Finset.mem_filter.mp huA).2
        have hvT : v.1 ∉ st.terminalSet := by
          rw [st.terminalSet_eq_compl_activeSet]; exact fun h => Finset.mem_compl.mp h (Finset.mem_filter.mp hvA).2
        simpa [huT, hvT] using hlip)
      (fun u v huv hor => by
        have hadj := (hnz u v).mp huv
        have hlip := abs_collapsedDist_sub_le_of_adj hL3 st.terminalSet i.1 hadj
        have horT : u.1 ∈ st.terminalSet ∨ v.1 ∈ st.terminalSet := by
          rw [st.terminalSet_eq_compl_activeSet]
          exact hor.imp (fun hu => Finset.mem_compl.mpr fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            (fun hv => Finset.mem_compl.mpr fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        simp only [horT, ↓reduceIte] at hlip
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hlip))
      i (collapsedDist_self H.L st.terminalSet i.1)).1
    let e : {u // u ∈ Q ∩ st.activeSet} ≃ {k // k ∈ A_Q} :=
      { toFun := fun k => ⟨⟨k.1, (Finset.mem_inter.mp k.2).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp k.2).2⟩⟩
        invFun := fun k => ⟨k.1.1, Finset.mem_inter.mpr ⟨k.1.2, (Finset.mem_filter.mp k.2).2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hL_eq : Traces.vecNorm (fun k : {u // u ∈ Q ∩ st.activeSet} =>
          (Real.exp (α * collapsedDist H.L st.terminalSet i.1 k.1) : ℂ) *
            RHat i ⟨k.1, (Finset.mem_inter.mp k.2).1⟩) =
        Traces.vecNorm (fun k : {u // u ∈ A_Q} =>
          (Real.exp (α * collapsedDist H.L st.terminalSet i.1 k.1.1) : ℂ) * RHat k.1 i) := by
      unfold Traces.vecNorm Traces.vecNormSq; congr 1
      refine Fintype.sum_equiv e _ _ fun k => ?_
      have hsym : RHat i ⟨k.1, (Finset.mem_inter.mp k.2).1⟩ = RHat ⟨k.1, (Finset.mem_inter.mp k.2).1⟩ i :=
        congrFun (congrFun hRHat_sym ⟨k.1, (Finset.mem_inter.mp k.2).1⟩) i
      simp only [e, Equiv.coe_fn_mk, hsym]
    have hR_eq : Traces.vecNorm (fun k : {u // u ∈ Q ∩ st.activeSet} =>
          RHat i ⟨k.1, (Finset.mem_inter.mp k.2).1⟩) =
        Traces.vecNorm (fun k : {u // u ∈ A_Q} => RHat k.1 i) := by
      unfold Traces.vecNorm Traces.vecNormSq; congr 1
      refine Fintype.sum_equiv e _ _ fun k => ?_
      have hsym : RHat i ⟨k.1, (Finset.mem_inter.mp k.2).1⟩ = RHat ⟨k.1, (Finset.mem_inter.mp k.2).1⟩ i :=
        congrFun (congrFun hRHat_sym ⟨k.1, (Finset.mem_inter.mp k.2).1⟩) i
      simp only [e, Equiv.coe_fn_mk, hsym]
    rw [hL_eq, hR_eq]; exact htail
  · intro i hiA RHatExt
    have hsub_op : Traces.OpNormLe (Traces.submat RHat A_Q A_Q) (st.t * (P.c_r / 2))⁻¹ := by
      have h1 := Traces.opNormLe_submat_of_dissipative hHerm st.E hd_nn hM_R hR_M A_Q A_Q
        hct_pos hct_pos hd_A hd_A
      simpa [Real.sqrt_mul_self hct_pos.le] using h1
    let iA : {k // k ∈ A_Q} := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiA⟩⟩
    let e_i : {k // k ∈ A_Q} → ℂ := fun k => if k = iA then 1 else 0
    have he_norm : Traces.vecNorm e_i = 1 := by
      unfold Traces.vecNorm Traces.vecNormSq
      rw [Finset.sum_eq_single iA (fun k _ hne => by simp [e_i, hne]) (fun h => absurd (Finset.mem_univ iA) h)]
      simp [e_i]
    have hmul_eq : ∀ k : {u // u ∈ A_Q}, (Traces.submat RHat A_Q A_Q *ᵥ e_i) k = RHat i k.1 := fun k => by
      simp only [Matrix.mulVec, dotProduct, Traces.submat, e_i]
      rw [Finset.sum_eq_single iA (fun j _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ iA) h)]
      simp only [↓reduceIte, mul_one, iA]
      exact (congrFun (congrFun hRHat_sym k.1) i).symm
    have hrow_AQ : Traces.vecNorm (fun k : {u // u ∈ A_Q} => RHat i k.1) ≤ (st.t * (P.c_r / 2))⁻¹ := by
      have h2 := hsub_op.2 e_i
      rw [he_norm, mul_one] at h2
      have heq : (Traces.submat RHat A_Q A_Q *ᵥ e_i) = fun k : {u // u ∈ A_Q} => RHat i k.1 :=
        funext hmul_eq
      rwa [heq] at h2
    have hnorm_eq : Traces.vecNorm (fun j : {u // u ∈ st.activeSet} => RHatExt j.1) =
        Traces.vecNorm (fun k : {u // u ∈ A_Q} => RHat i k.1) := by
      unfold Traces.vecNorm Traces.vecNormSq; congr 1
      rw [Finset.sum_coe_sort st.activeSet (fun j => ‖RHatExt j‖ ^ 2)]
      have hsub_sum : ∑ j ∈ st.activeSet, ‖RHatExt j‖ ^ 2 = ∑ j ∈ Q ∩ st.activeSet, ‖RHatExt j‖ ^ 2 := by
        symm; exact Finset.sum_subset Finset.inter_subset_right fun j hjA hjnot => by
          have hjQ : j ∉ Q := fun hQ => hjnot (Finset.mem_inter.mpr ⟨hQ, hjA⟩)
          simp [RHatExt, hjQ]
      rw [hsub_sum]
      refine Finset.sum_bij (fun j hj => (⟨⟨j, (Finset.mem_inter.mp hj).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hj).2⟩⟩ : {k // k ∈ A_Q}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg (fun x => x.1.1) h)
        (fun k _ => ⟨k.1.1, Finset.mem_inter.mpr ⟨k.1.2, (Finset.mem_filter.mp k.2).2⟩, rfl⟩)
        (fun j hj => by simp [RHatExt, (Finset.mem_inter.mp hj).1])
    rw [hnorm_eq]; exact hrow_AQ

/-- Bundled small-clock entry threshold predicate depending only on `(P, t)`. -/
def HeatEntryClockOK (P : ScaleParams) (t : ℝ) : Prop :=
  t ≤ 1 / 4 ∧
  t ^ (5000 : ℕ) ≤ P.c_r / 2 ∧
  t * (P.c_r / 2) ≤ 12 ∧
  2 * (P.C_met * t ^ (-(103 / 100 : ℝ))) ≤ t ^ (-4 : ℝ) ∧
  (clearingRPad P t : ℝ) ≤ 10 * t ^ (-4 : ℝ) ∧
  clearingRPad P t ≤ clearingRConn t ∧
  t ^ (-Freedman.nuPar) * (2 * (clearingRPad P t : ℝ) + 1) ^ 3 ≤ t ^ (-30 : ℝ) ∧
  2 * (clearingRPad P t : ℝ) + t ^ (-Freedman.nuPar) * t ^ (-8 : ℝ) ≤ t ^ (-10 : ℝ) ∧
  (t * P.c_r)⁻¹ * (t ^ (5001 : ℕ) + 12 * Real.exp (-(t * (P.c_r / 2) / 24 * (2 * t ^ (-4 : ℝ))))) *
    (t * (P.c_r / 2))⁻¹ ≤ t ^ (4950 : ℕ) ∧
  Real.sqrt (t ^ (-30 : ℝ)) * t ^ (4950 : ℕ) ≤ t ^ (4900 : ℕ) ∧
  (1 + t ^ (-10 : ℝ)) ^ Freedman.betaPar * t ^ (4950 : ℕ) ≤ 1 ∧
  (P.C_A + 1) * t ^ (4950 : ℕ) +
    (2 * P.M_aux + 3 * P.C_r + 2) * (P.C_r / P.c_A + 2) * t ^ (5000 : ℕ) ≤ t / 2

/-- Uniform small-clock threshold `t_entry > 0` depending ONLY on `P : ScaleParams`,
discharging all geometric and exponential-tail inequalities for `mkHeatEntryData`. -/
theorem exists_heatEntry_thresh (P : ScaleParams) :
    ∃ t_entry : ℝ, 0 < t_entry ∧ t_entry ≤ 1 / 4 ∧
      ∀ {t : ℝ}, 0 < t → t ≤ t_entry → HeatEntryClockOK P t := by
  have hcr : 0 < P.c_r := P.hcr_pos
  have hCr : 0 < P.C_r := lt_of_lt_of_le hcr P.hcr_le
  have hcA : 0 < P.c_A := P.hcA_pos
  have hCA : 0 < P.C_A := lt_of_lt_of_le hcA P.hcA_le
  have hMaux : 0 < P.M_aux := P.hMaux_pos
  have hcD : 0 < P.c_r / 2 := half_pos hcr
  have hCmet : 0 < P.C_met := P.hCmet_pos
  obtain ⟨t_exp, hte_pos, _, hte_bd⟩ := HeatDynamics.exists_threshold_poly_stretched_exp
    (C_poly := 12) (M := 5001) (c := P.c_r / 24) (c' := 0) (γ_lo := 1) (γ_hi := 3)
    (by norm_num) (by norm_num) (by positivity) le_rfl zero_lt_one (by norm_num)
  let K_def : ℝ := (P.C_A + 1) +
    (2 * P.M_aux + 3 * P.C_r + 2) * (P.C_r / P.c_A + 2) + 1
  have hKdef_pos : 0 < K_def := by dsimp only [K_def]; positivity
  have hcr2_pos : 0 < (P.c_r ^ 2 / 8) ^ (1 / 40 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  let t1 : ℝ := min (1 / 4) (min t_exp (min (P.c_r / 2) (min (12 / (P.c_r / 2))
    (min (1 / (2 * P.C_met + 1)) (min (1 / 100000) (min ((P.c_r ^ 2 / 8) ^ (1 / 40 : ℝ)) (1 / (4 * K_def))))))))
  have ht1_pos : 0 < t1 := lt_min (by norm_num) (lt_min hte_pos (lt_min hcD (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by norm_num) (lt_min hcr2_pos (by positivity)))))))
  refine ⟨t1, ht1_pos, min_le_left _ _, fun {t} ht0 ht_le => ?_⟩
  have ht_q : t ≤ 1 / 4 := ht_le.trans (min_le_left _ _)
  have ht1 : t ≤ 1 := ht_q.trans (by norm_num)
  have ht_exp : t ≤ t_exp := ht_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_cr : t ≤ P.c_r / 2 := ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht_12 : t ≤ 12 / (P.c_r / 2) := ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have ht_met : t ≤ 1 / (2 * P.C_met + 1) := ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have ht_1e5 : t ≤ 1 / 100000 := ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have ht_cr2 : t ≤ (P.c_r ^ 2 / 8) ^ (1 / 40 : ℝ) := ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
  have ht_Kdef : t ≤ 1 / (4 * K_def) := ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))
  have h1_le_m4 : (1 : ℝ) ≤ t ^ (-4 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
  have hmet_le : 2 * (P.C_met * t ^ (-(103 / 100 : ℝ))) ≤ t ^ (-4 : ℝ) := by
    have hpow : t ^ (-(103 / 100 : ℝ)) = t ^ (297 / 100 : ℝ) * t ^ (-4 : ℝ) := by
      rw [← Real.rpow_add ht0]; congr 1; norm_num
    have ht297 : t ^ (297 / 100 : ℝ) ≤ t := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num : (1 : ℝ) ≤ 297 / 100)
    have hcoeff : 2 * P.C_met * t ≤ 1 := by
      have h1 := (le_div_iff₀ (by positivity : 0 < 2 * P.C_met + 1)).mp ht_met
      nlinarith only [h1, ht0, hCmet]
    have hcoeff' : 2 * P.C_met * t ^ (297 / 100 : ℝ) ≤ 1 := by nlinarith only [hcoeff, ht297, hCmet]
    rw [show 2 * (P.C_met * t ^ (-(103 / 100 : ℝ))) = (2 * P.C_met * t ^ (297 / 100 : ℝ)) * t ^ (-4 : ℝ) by rw [hpow]; ring]
    exact (mul_le_mul_of_nonneg_right hcoeff' (Real.rpow_nonneg ht0.le _)).trans (by rw [one_mul])
  have hpad_le : (clearingRPad P t : ℝ) ≤ 10 * t ^ (-4 : ℝ) := by
    unfold clearingRPad clearingRInner
    push_cast
    have hc1 := (Nat.ceil_lt_add_one (show 0 ≤ 8 * t ^ (-4 : ℝ) by positivity)).le
    have hf1 := Nat.floor_le (show 0 ≤ 2 * (P.C_met * t ^ (-(103 / 100 : ℝ))) by positivity)
    linarith only [hc1, hf1, hmet_le, h1_le_m4]
  have hpad_conn : clearingRPad P t ≤ clearingRConn t := by
    unfold clearingRConn
    refine Nat.le_floor (hpad_le.trans ?_)
    have hrel : t ^ (-8 : ℝ) = t ^ (-4 : ℝ) * t ^ (-4 : ℝ) := by rw [← Real.rpow_add ht0]; congr 1; norm_num
    have h10 : (10 : ℝ) ≤ t ^ (-4 : ℝ) := by
      have h1 : (4 : ℝ) ≤ t⁻¹ := by rw [le_inv_comm₀ (by norm_num) ht0]; norm_num; exact ht_q
      have h2 : (4 : ℝ) ^ (4 : ℝ) ≤ (t⁻¹) ^ (4 : ℝ) := Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
      rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le] at h2
      have h44 : (4 : ℝ) ^ (4 : ℝ) = 256 := by norm_num
      linarith only [h2, h44]
    rw [hrel]; exact mul_le_mul_of_nonneg_right h10 (Real.rpow_nonneg ht0.le _)
  have hcard_le : t ^ (-Freedman.nuPar) * (2 * (clearingRPad P t : ℝ) + 1) ^ 3 ≤ t ^ (-30 : ℝ) := by
    have h21 : 2 * (clearingRPad P t : ℝ) + 1 ≤ 21 * t ^ (-4 : ℝ) := by linarith only [hpad_le, h1_le_m4]
    have hcube : (2 * (clearingRPad P t : ℝ) + 1) ^ 3 ≤ 9261 * t ^ (-12 : ℝ) := by
      calc (2 * (clearingRPad P t : ℝ) + 1) ^ 3
          ≤ (21 * t ^ (-4 : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) h21 3
        _ = 9261 * (t ^ (-4 : ℝ)) ^ (3 : ℕ) := by ring
        _ = 9261 * t ^ (-12 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 2; norm_num
    have h9261 : (9261 : ℝ) ≤ t ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, le_inv_comm₀ (by norm_num) ht0]; linarith only [ht_1e5]
    have hnu : t ^ (-Freedman.nuPar) ≤ t ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.nuPar; norm_num)
    have hmul : t ^ (-Freedman.nuPar) * (2 * (clearingRPad P t : ℝ) + 1) ^ 3 ≤ t ^ (-14 : ℝ) := by
      calc t ^ (-Freedman.nuPar) * (2 * (clearingRPad P t : ℝ) + 1) ^ 3
          ≤ t ^ (-1 : ℝ) * (t ^ (-1 : ℝ) * t ^ (-12 : ℝ)) :=
            mul_le_mul hnu (hcube.trans (mul_le_mul_of_nonneg_right h9261 (Real.rpow_nonneg ht0.le _)))
              (by positivity) (Real.rpow_nonneg ht0.le _)
        _ = t ^ (-14 : ℝ) := by rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; norm_num
    exact hmul.trans (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num))
  have hdiam_le : 2 * (clearingRPad P t : ℝ) + t ^ (-Freedman.nuPar) * t ^ (-8 : ℝ) ≤ t ^ (-10 : ℝ) := by
    have h1 : 2 * (clearingRPad P t : ℝ) ≤ 20 * t ^ (-4 : ℝ) := by linarith only [hpad_le]
    have h20 : (20 : ℝ) ≤ t ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, le_inv_comm₀ (by norm_num) ht0]; linarith only [ht_1e5]
    have ha : 2 * (clearingRPad P t : ℝ) ≤ (1 / 2 : ℝ) * t ^ (-10 : ℝ) := by
      have h5 : 20 * t ^ (-4 : ℝ) ≤ t ^ (-5 : ℝ) := by
        calc 20 * t ^ (-4 : ℝ) ≤ t ^ (-1 : ℝ) * t ^ (-4 : ℝ) :=
              mul_le_mul_of_nonneg_right h20 (Real.rpow_nonneg ht0.le _)
          _ = t ^ (-5 : ℝ) := by rw [← Real.rpow_add ht0]; congr 1; norm_num
      have hhalf : t ^ (-5 : ℝ) ≤ (1 / 2 : ℝ) * t ^ (-10 : ℝ) := by
        have hrel : t ^ (-5 : ℝ) = t ^ (5 : ℝ) * t ^ (-10 : ℝ) := by rw [← Real.rpow_add ht0]; congr 1; norm_num
        have ht5 : t ^ (5 : ℝ) ≤ 1 / 2 := (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num : (1 : ℝ) ≤ 5)).trans (by rw [Real.rpow_one]; linarith only [ht_q])
        rw [hrel]; exact mul_le_mul_of_nonneg_right ht5 (Real.rpow_nonneg ht0.le _)
      exact h1.trans (h5.trans hhalf)
    have hb : t ^ (-Freedman.nuPar) * t ^ (-8 : ℝ) ≤ (1 / 2 : ℝ) * t ^ (-10 : ℝ) := by
      rw [← Real.rpow_add ht0]
      have hrel : t ^ (-Freedman.nuPar + -8 : ℝ) = t ^ (2 - Freedman.nuPar : ℝ) * t ^ (-10 : ℝ) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      have ht1p : t ^ (2 - Freedman.nuPar : ℝ) ≤ 1 / 2 :=
        (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.nuPar; norm_num : (1 : ℝ) ≤ 2 - Freedman.nuPar)).trans
          (by rw [Real.rpow_one]; linarith only [ht_q])
      rw [hrel]; exact mul_le_mul_of_nonneg_right ht1p (Real.rpow_nonneg ht0.le _)
    linarith only [ha, hb]
  have hrow_tail : (t * P.c_r)⁻¹ * (t ^ (5001 : ℕ) +
      12 * Real.exp (-(t * (P.c_r / 2) / 24 * (2 * t ^ (-4 : ℝ))))) * (t * (P.c_r / 2))⁻¹ ≤
      t ^ (4950 : ℕ) := by
    have harg : t * (P.c_r / 2) / 24 * (2 * t ^ (-4 : ℝ)) = (P.c_r / 24) * t ^ (-3 : ℝ) := by
      have h1 : t * t ^ (-4 : ℝ) = t ^ (-3 : ℝ) := by
        calc t * t ^ (-4 : ℝ) = t ^ (1 : ℝ) * t ^ (-4 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ ((1 : ℝ) + (-4 : ℝ)) := (Real.rpow_add ht0 _ _).symm
          _ = t ^ (-3 : ℝ) := by norm_num
      calc t * (P.c_r / 2) / 24 * (2 * t ^ (-4 : ℝ))
          = (P.c_r / 24) * (t * t ^ (-4 : ℝ)) := by ring
        _ = (P.c_r / 24) * t ^ (-3 : ℝ) := by rw [h1]
    have hexp_sm : 12 * Real.exp (-(P.c_r / 24 * t ^ (-3 : ℝ))) ≤ t ^ (5001 : ℕ) := by
      have h := hte_bd t ht0 ht_exp
      simp only [zero_mul, neg_zero, Real.exp_zero] at h
      have hmul := mul_le_mul_of_nonneg_right h (pow_nonneg ht0.le 5001)
      rw [one_mul] at hmul
      have hcan : t ^ (-5001 : ℝ) * t ^ (5001 : ℕ) = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; norm_num
      have hrew : 12 * t ^ (-5001 : ℝ) * Real.exp (-(P.c_r / 24) * t ^ (-3 : ℝ)) * t ^ (5001 : ℕ) =
          12 * Real.exp (-(P.c_r / 24 * t ^ (-3 : ℝ))) := by
        rw [show -(P.c_r / 24) * t ^ (-3 : ℝ) = -(P.c_r / 24 * t ^ (-3 : ℝ)) by ring]
        calc 12 * t ^ (-5001 : ℝ) * Real.exp (-(P.c_r / 24 * t ^ (-3 : ℝ))) * t ^ (5001 : ℕ)
            = 12 * (t ^ (-5001 : ℝ) * t ^ (5001 : ℕ)) * Real.exp (-(P.c_r / 24 * t ^ (-3 : ℝ))) := by ring
          _ = 12 * Real.exp (-(P.c_r / 24 * t ^ (-3 : ℝ))) := by rw [hcan, mul_one]
      linarith only [hmul, hrew]
    rw [harg]
    have hsum2 : t ^ (5001 : ℕ) + 12 * Real.exp (-(P.c_r / 24 * t ^ (-3 : ℝ))) ≤ 2 * t ^ (5001 : ℕ) := by
      linarith only [hexp_sm]
    have hcr2_bd : t ^ (40 : ℕ) ≤ P.c_r ^ 2 / 8 := by
      have h1 : t ^ (40 : ℝ) ≤ ((P.c_r ^ 2 / 8) ^ (1 / 40 : ℝ)) ^ (40 : ℝ) :=
        Real.rpow_le_rpow ht0.le ht_cr2 (by norm_num)
      rw [← Real.rpow_mul (by positivity), show (1 / 40 : ℝ) * 40 = 1 by norm_num, Real.rpow_one] at h1
      rwa [show t ^ (40 : ℝ) = t ^ (40 : ℕ) by rw [← Real.rpow_natCast]; norm_num] at h1
    have hinv_bd : (t * P.c_r)⁻¹ * (2 * t ^ (5001 : ℕ)) * (t * (P.c_r / 2))⁻¹ ≤ t ^ (4950 : ℕ) := by
      have hpos_den : 0 < (t * P.c_r) * (t * (P.c_r / 2)) := mul_pos (mul_pos ht0 hcr) (mul_pos ht0 hcD)
      have hlhs : (t * P.c_r)⁻¹ * (2 * t ^ (5001 : ℕ)) * (t * (P.c_r / 2))⁻¹ =
          (2 * t ^ (5001 : ℕ)) / ((t * P.c_r) * (t * (P.c_r / 2))) := by
        field_simp [ht0.ne', hcr.ne']
      rw [hlhs, div_le_iff₀ hpos_den]
      have hpow : t ^ (5001 : ℕ) = t ^ (4950 : ℕ) * t ^ (2 : ℕ) * t ^ (49 : ℕ) := by ring
      have ht49 : t ^ (49 : ℕ) ≤ t ^ (40 : ℕ) := pow_le_pow_of_le_one ht0.le ht1 (by omega)
      have hcr4 : 2 * t ^ (49 : ℕ) ≤ P.c_r ^ 2 / 2 := by linarith only [ht49, hcr2_bd, pow_nonneg ht0.le 49]
      have hrhs : t ^ (4950 : ℕ) * ((t * P.c_r) * (t * (P.c_r / 2))) =
          (t ^ (4950 : ℕ) * t ^ (2 : ℕ)) * (P.c_r ^ 2 / 2) := by ring
      rw [show 2 * t ^ (5001 : ℕ) = (t ^ (4950 : ℕ) * t ^ (2 : ℕ)) * (2 * t ^ (49 : ℕ)) by rw [hpow]; ring, hrhs]
      exact mul_le_mul_of_nonneg_left hcr4 (by positivity)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum2 (by positivity)) (by positivity)).trans hinv_bd
  have hblk_sm : Real.sqrt (t ^ (-30 : ℝ)) * t ^ (4950 : ℕ) ≤ t ^ (4900 : ℕ) := by
    have hsq : Real.sqrt (t ^ (-30 : ℝ)) = t ^ (-15 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]; congr 1; norm_num
    rw [hsq, ← Real.rpow_natCast, ← Real.rpow_add ht0, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)
  have hwt_sm : (1 + t ^ (-10 : ℝ)) ^ Freedman.betaPar * t ^ (4950 : ℕ) ≤ 1 := by
    have h1m10 : (1 : ℝ) ≤ t ^ (-10 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
    have hbase : 1 + t ^ (-10 : ℝ) ≤ 2 * t ^ (-10 : ℝ) := by linarith only [h1m10]
    have hpow1 : (1 + t ^ (-10 : ℝ)) ^ Freedman.betaPar ≤ (2 * t ^ (-10 : ℝ)) ^ (1 : ℝ) :=
      (Real.rpow_le_rpow (by positivity) hbase (by unfold Freedman.betaPar; norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [h1m10]) (by unfold Freedman.betaPar; norm_num))
    rw [Real.rpow_one] at hpow1
    have h2 : 2 * t ^ (-10 : ℝ) * t ^ (4950 : ℕ) = 2 * t ^ (4940 : ℝ) := by
      rw [← Real.rpow_natCast, mul_assoc, ← Real.rpow_add ht0]; congr 2; norm_num
    have h3 : 2 * t ^ (4940 : ℝ) ≤ 1 := by
      have h4 : t ^ (4940 : ℝ) ≤ t := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num : (1 : ℝ) ≤ 4940)
      linarith only [h4, ht_q]
    exact (mul_le_mul_of_nonneg_right hpow1 (pow_nonneg ht0.le _)).trans (by linarith only [h2, h3])
  have hdef_sm : (P.C_A + 1) * t ^ (4950 : ℕ) +
      (2 * P.M_aux + 3 * P.C_r + 2) * (P.C_r / P.c_A + 2) * t ^ (5000 : ℕ) ≤ t / 2 := by
    have h1 : t ^ (5000 : ℕ) ≤ t ^ (4950 : ℕ) := pow_le_pow_of_le_one ht0.le ht1 (by omega)
    have h2 : t ^ (4950 : ℕ) ≤ t ^ (2 : ℕ) := pow_le_pow_of_le_one ht0.le ht1 (by omega)
    have hA : (P.C_A + 1) * t ^ (4950 : ℕ) ≤ (P.C_A + 1) * t ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hB : (2 * P.M_aux + 3 * P.C_r + 2) * (P.C_r / P.c_A + 2) * t ^ (5000 : ℕ) ≤
        (2 * P.M_aux + 3 * P.C_r + 2) * (P.C_r / P.c_A + 2) * t ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    have hK_le : (P.C_A + 1) * t ^ (4950 : ℕ) +
        (2 * P.M_aux + 3 * P.C_r + 2) * (P.C_r / P.c_A + 2) * t ^ (5000 : ℕ) ≤ K_def * t ^ (2 : ℕ) := by
      have h3 : (P.C_A + 1) * t ^ (2 : ℕ) + (2 * P.M_aux + 3 * P.C_r + 2) * (P.C_r / P.c_A + 2) * t ^ (2 : ℕ) ≤
          K_def * t ^ (2 : ℕ) := by
        dsimp only [K_def]; linarith only [sq_nonneg t]
      linarith only [hA, hB, h3]
    have hKt : t * (4 * K_def) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 4 * K_def)).mp ht_Kdef
    have hKt2 : K_def * t ^ (2 : ℕ) ≤ t / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hKt ht0.le
      have hr : t * (t * (4 * K_def)) = 4 * (K_def * t ^ (2 : ℕ)) := by ring
      linarith only [hmul, hr, ht0]
    exact hK_le.trans hKt2
  exact ⟨ht_q, (pow_le_pow_of_le_one ht0.le ht1 (by omega : 1 ≤ 5000)).trans (by simpa using ht_cr),
    (le_div_iff₀ hcD).mp ht_12, hmet_le, hpad_le, hpad_conn, hcard_le, hdiam_le,
    hrow_tail, hblk_sm, hwt_sm, hdef_sm⟩

/-- **Cut-Box `t^{4950}` Entry Row Transfer**:
Directly applies `StageTrans.clearingCutBox_entry_and_prefix_transfer` to `Q_in = heatNearSet inp`. -/
theorem clearingCutBox_entry_row_diff_le (P : ScaleParams) (H : HorizonConfig P)
    (η : Torus3D H.L → Bool) (st : GlobalStageState H.L) (hleg : LegalStageBoundary P H η st)
    (B : Finset (Torus3D H.L)) (_hB_mem : B ∈ eligibleSmallComponents st (clearingRConn st.t))
    (hL_met : 4 * (Nat.ceil (2 * (P.C_met * st.t ^ (-(103 / 100 : ℝ)))) + 2) + 2 < H.L)
    (hprec_half : st.t ^ (5000 : ℕ) ≤ P.c_r / 2)
    (hct12 : st.t * (P.c_r / 2) ≤ 12)
    (hmet_le : 2 * (P.C_met * st.t ^ (-(103 / 100 : ℝ))) ≤ st.t ^ (-4 : ℝ))
    (hrow_tail : (st.t * P.c_r)⁻¹ * (st.t ^ (5001 : ℕ) +
      12 * Real.exp (-(st.t * (P.c_r / 2) / 24 * (2 * st.t ^ (-4 : ℝ))))) *
      (st.t * (P.c_r / 2))⁻¹ ≤ st.t ^ (4950 : ℕ))
    (hQ_card : ((clearingCutBox H.L st.terminalSet B (clearingRInner st.t)).card : ℝ) ≤ st.t ^ (-30 : ℝ))
    (hblk_sm : Real.sqrt (st.t ^ (-30 : ℝ)) * st.t ^ (4950 : ℕ) ≤ st.t ^ (4900 : ℕ)) :
    let Q := clearingCutBox H.L st.terminalSet B (clearingRInner st.t)
    let A0 := Q ∩ st.activeSet
    let Q_in := A0.filter (fun w => ∃ b ∈ B, (torusL1Dist H.L w b : ℝ) ≤ 2 * st.t ^ (-4 : ℝ))
    let RHat := (cutSchrodingerMat H.L Q st.storedDiag st.E)⁻¹
    let G0Hat : Matrix (Torus3D H.L) (Torus3D H.L) ℂ :=
      fun i j => if hi : i ∈ Q then if hj : j ∈ Q then RHat ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
    (∀ i ∈ Q_in, Traces.vecNorm (fun j : {u // u ∈ st.activeSet} => G0Hat i j.1 - st.fullRes i j.1) ≤
      st.t ^ (4950 : ℕ)) ∧
    Traces.OpNormLe (Traces.submat (G0Hat - st.fullRes) Q_in Q_in) (st.t ^ (4900 : ℕ)) := by
  intro Q A0 Q_in RHat G0Hat
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  have ht_pos : 0 < st.t := hleg.t_eq ▸ H.clock_pos st.stage
  have ht1 : st.t ≤ 1 := hleg.t_eq ▸ H.clock_le_one st.stage
  have htail := clearingCutBox_exp_active_tail P H η st hleg B (clearingRInner st.t) hL_met hprec_half hct12
  have hRHat_eq : RHat * Traces.submat ((-Operator.torusAdj3D H.L) - (st.E : ℂ) • 1 -
      Matrix.diagonal (fun k => -st.storedDiag k)) Q Q = 1 := by
    rw [← cutSchrodingerMat_eq_submat_storedDiag hL3 Q st.storedDiag st.E]; exact htail.2.1
  have hQin_sub : Q_in ⊆ Q ∩ st.activeSet := Finset.filter_subset _ _
  let α : ℝ := st.t * (P.c_r / 2) / 24
  have hα_nn : 0 ≤ α := by dsimp only [α]; have := P.hcr_pos; positivity
  refine clearingCutBox_entry_and_prefix_transfer P H η st hleg B (clearingRInner st.t) Q_in hQin_sub
    RHat (α := α) (d_cut := 2 * st.t ^ (-4 : ℝ)) (ε_row := st.t ^ (4950 : ℕ))
    hα_nn (pow_nonneg ht_pos.le 4950) hRHat_eq
    (fun i k => collapsedDist H.L st.terminalSet i.1 k.1)
    (fun i k hbdy => ?_) (fun i => htail.2.2.1 ⟨i.1, (Finset.mem_inter.mp (hQin_sub i.2)).1⟩)
    (fun i => ?_) ?_
  · rcases (Finset.mem_filter.mp i.2).2 with ⟨b, hbB, hib⟩
    have hib_nat : torusL1Dist H.L i.1 b ≤ Nat.floor (2 * st.t ^ (-4 : ℝ)) := Nat.le_floor hib
    have hdist_nat := clearingCutBox_inner_dist_to_bdy st.terminalSet B (clearingRInner st.t)
      (Nat.floor (2 * st.t ^ (-4 : ℝ))) ⟨b, hbB, hib_nat⟩ hbdy
    have hRinner : 8 * st.t ^ (-4 : ℝ) ≤ (clearingRInner st.t : ℝ) := Nat.le_ceil _
    have hfl : (Nat.floor (2 * st.t ^ (-4 : ℝ)) : ℝ) ≤ 2 * st.t ^ (-4 : ℝ) :=
      Nat.floor_le (by positivity)
    have hdist_real : 8 * st.t ^ (-4 : ℝ) ≤ (torusL1Dist H.L i.1 k.1 : ℝ) + 2 * st.t ^ (-4 : ℝ) + 1 := by
      have hcast : (clearingRInner st.t : ℝ) ≤
          (torusL1Dist H.L i.1 k.1 : ℝ) + (Nat.floor (2 * st.t ^ (-4 : ℝ)) : ℝ) + 1 := by
        exact_mod_cast hdist_nat
      linarith only [hRinner, hfl, hcast]
    have h1_le_m4 : (1 : ℝ) ≤ st.t ^ (-4 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by norm_num)
    have hmet := hleg.collapsed_metric i.1 k.1
    linarith only [hdist_real, h1_le_m4, hmet, hmet_le]
  · have hiA : i.1 ∈ st.activeSet := (Finset.mem_inter.mp (hQin_sub i.2)).2
    have hrow := htail.2.2.2 ⟨i.1, (Finset.mem_inter.mp (hQin_sub i.2)).1⟩ hiA
    exact (mul_le_mul_of_nonneg_left hrow (by have := P.hcr_pos; positivity)).trans hrow_tail
  · have hcard_le : (Q_in.card : ℝ) ≤ st.t ^ (-30 : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card (hQin_sub.trans Finset.inter_subset_left))).trans hQ_card
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcard_le) (pow_nonneg ht_pos.le _)).trans hblk_sm

/-- Private helper: active diagonal resolvent bound valid for both `.coupled` and `.aux` sites. -/
private lemma fullRes_diag_le_of_legal (P : ScaleParams) (H : HorizonConfig P)
    (η : Torus3D H.L → Bool) (stE : GlobalStageState H.L) (hlegE : LegalStageBoundary P H η stE)
    {i : Torus3D H.L} (hiA : i ∈ stE.activeSet) :
    ‖stE.fullRes i i‖ ≤ P.C_r / (P.c_A * min 1 P.c_ell) := by
  have hU := hlegE.exact_reset i hiA
  have hCr_pos : 0 < P.C_r := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hmin_pos : 0 < min 1 P.c_ell := lt_min zero_lt_one P.hcell_pos
  have hA_lo : P.c_A ≤ ‖stE.siteA i‖ := (hlegE.A_bounds i hiA).1
  have hr_hi : ‖(stE.site i).rExact‖ ≤ P.C_r := (hlegE.r_bounds i hiA).2.2
  unfold GlobalStageState.siteU at hU
  unfold GlobalStageState.siteA at hA_lo
  by_cases hc : (stE.site i).kind = .coupled
  · rw [ite_eq_left hc] at hU hA_lo
    have hAG : Replay.A_coupled (stE.site i).a stE.t (stE.site i).rExact * stE.fullRes i i =
        (stE.site i).rExact := sub_eq_zero.mp hU
    have h1 : P.c_A * ‖stE.fullRes i i‖ ≤ P.C_r := by
      calc P.c_A * ‖stE.fullRes i i‖ ≤ ‖Replay.A_coupled (stE.site i).a stE.t (stE.site i).rExact‖ * ‖stE.fullRes i i‖ :=
            mul_le_mul_of_nonneg_right hA_lo (norm_nonneg _)
        _ = ‖(stE.site i).rExact‖ := by rw [← norm_mul, hAG]
        _ ≤ P.C_r := hr_hi
    have h2 : P.c_A * min 1 P.c_ell * ‖stE.fullRes i i‖ ≤ P.C_r := by
      have hle : P.c_A * min 1 P.c_ell ≤ P.c_A := by
        simpa using mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) P.c_ell) P.hcA_pos.le
      exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans h1
    exact (le_div_iff₀ (mul_pos P.hcA_pos hmin_pos)).mpr (by linarith only [h2])
  · rw [ite_eq_right hc] at hU hA_lo
    have hAG : ((stE.site i).ℓ : ℂ) * stE.fullRes i i =
        (stE.site i).rExact / ((stE.site i).ℓ : ℂ) := sub_eq_zero.mp hU
    have hℓ_lo : P.c_ell ≤ (stE.site i).ℓ := (hlegE.ell_bounds i hiA).1
    have hℓ_pos : 0 < (stE.site i).ℓ := lt_of_lt_of_le P.hcell_pos hℓ_lo
    have h1 : P.c_A * ‖stE.fullRes i i‖ ≤ P.C_r / P.c_ell := by
      calc P.c_A * ‖stE.fullRes i i‖ ≤ ‖((stE.site i).ℓ : ℂ)‖ * ‖stE.fullRes i i‖ :=
            mul_le_mul_of_nonneg_right hA_lo (norm_nonneg _)
        _ = ‖(stE.site i).rExact‖ / (stE.site i).ℓ := by
            rw [← norm_mul, hAG, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hℓ_pos]
        _ ≤ P.C_r / P.c_ell := div_le_div₀ hCr_pos.le hr_hi P.hcell_pos hℓ_lo
    have h2 : P.c_A * min 1 P.c_ell * ‖stE.fullRes i i‖ ≤ P.C_r := by
      have hle : P.c_A * min 1 P.c_ell ≤ P.c_A * P.c_ell :=
        mul_le_mul_of_nonneg_left (min_le_right 1 P.c_ell) P.hcA_pos.le
      have h3 : P.c_A * P.c_ell * ‖stE.fullRes i i‖ ≤ P.C_r := by
        have hm := (le_div_iff₀ P.hcell_pos).mp h1; linarith only [hm]
      exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans h3
    exact (le_div_iff₀ (mul_pos P.hcA_pos hmin_pos)).mpr (by linarith only [h2])

/-- Private helper: congruence for zero-padded inverse of `cutSchrodingerMat`. -/
private lemma cutSchrodingerMat_inv_congr {L : ℕ} [NeZero L]
    {Q₁ Q₂ : Finset (Torus3D L)} (hQ : Q₁ = Q₂) {y₁ y₂ : Torus3D L → ℂ} (hy : y₁ = y₂)
    {E₁ E₂ : ℝ} (hE : E₁ = E₂) (i j : Torus3D L) :
    (if hi : i ∈ Q₁ then if hj : j ∈ Q₁ then (cutSchrodingerMat L Q₁ y₁ E₁)⁻¹ ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0) =
    (if hi : i ∈ Q₂ then if hj : j ∈ Q₂ then (cutSchrodingerMat L Q₂ y₂ E₂)⁻¹ ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0) := by
  subst hQ; subst hy; subst hE; rfl

/-- Private helper: entry spatial decay bound `hG0_spatial` on `heatNearSet inp`. -/
private lemma mkHeatEntry_G0_spatial (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool)
    (inp : HeatBoxInput H.L) (stE : GlobalStageState H.L) (hlegE : LegalStageBoundary P H η stE)
    (E : ℝ) (ht_eq : inp.t = stE.t) (hA0_act : ∀ x ∈ inp.A0, x ∈ stE.activeSet)
    (hdiam : ∀ x ∈ inp.Q, ∀ y ∈ inp.Q, (torusL1Dist H.L x y : ℝ) ≤ inp.t ^ (-10 : ℝ))
    (hwt_sm : (1 + inp.t ^ (-10 : ℝ)) ^ Freedman.betaPar * inp.t ^ (4950 : ℕ) ≤ 1)
    {i j : Torus3D H.L} (hi : i ∈ heatNearSet inp) (hj : j ∈ heatNearSet inp)
    (hpt : ‖(cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹
      ⟨i, inp.hA0_sub_Q (Finset.mem_filter.mp hi).1⟩
      ⟨j, inp.hA0_sub_Q (Finset.mem_filter.mp hj).1⟩ - stE.fullRes i j‖ ≤ inp.t ^ (4950 : ℕ)) :
    (1 + (torusL1Dist H.L i j : ℝ)) ^ Freedman.betaPar *
      ‖(cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹
        ⟨i, inp.hA0_sub_Q (Finset.mem_filter.mp hi).1⟩
        ⟨j, inp.hA0_sub_Q (Finset.mem_filter.mp hj).1⟩‖ ≤ heatEntryABound P := by
  have hiQ : i ∈ inp.Q := inp.hA0_sub_Q (Finset.mem_filter.mp hi).1
  have hjQ : j ∈ inp.Q := inp.hA0_sub_Q (Finset.mem_filter.mp hj).1
  have hiA : i ∈ stE.activeSet := hA0_act i (Finset.mem_filter.mp hi).1
  have hjA : j ∈ stE.activeSet := hA0_act j (Finset.mem_filter.mp hj).1
  have ht0 : 0 < inp.t := inp.ht_pos
  have htri : ‖(cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hiQ⟩ ⟨j, hjQ⟩‖ ≤
      ‖stE.fullRes i j‖ + inp.t ^ (4950 : ℕ) := by
    have h1 := norm_add_le (stE.fullRes i j)
      ((cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hiQ⟩ ⟨j, hjQ⟩ - stE.fullRes i j)
    rw [add_sub_cancel] at h1; linarith only [h1, hpt]
  have hwt_nn : 0 ≤ (1 + (torusL1Dist H.L i j : ℝ)) ^ Freedman.betaPar := by positivity
  have hwt_err : (1 + (torusL1Dist H.L i j : ℝ)) ^ Freedman.betaPar * inp.t ^ (4950 : ℕ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by linarith only [hdiam i hiQ j hjQ]) (by unfold Freedman.betaPar; norm_num))
      (pow_nonneg ht0.le _)).trans hwt_sm
  have hmain : (1 + (torusL1Dist H.L i j : ℝ)) ^ Freedman.betaPar * ‖stE.fullRes i j‖ ≤
      3 * (P.C_sp / P.c_A) + P.C_r / (P.c_A * min 1 P.c_ell) := by
    by_cases hij : i = j
    · subst hij
      rw [torusL1Dist_self, Nat.cast_zero, add_zero, Real.one_rpow, one_mul]
      have hG_le := fullRes_diag_le_of_legal P H η stE hlegE hiA
      have hCsp_nn : 0 ≤ 3 * (P.C_sp / P.c_A) := by have := P.hCsp_ge1; have := P.hcA_pos; positivity
      linarith only [hG_le, hCsp_nn]
    · have hsp := hlegE.spatial_decay i hiA j hjA hij
      unfold GlobalStageState.activeOffDiagWnorm at hsp
      have hAi : Real.sqrt P.c_A ≤ Real.sqrt ‖stE.siteA i‖ := Real.sqrt_le_sqrt (hlegE.A_bounds i hiA).1
      have hAj : Real.sqrt P.c_A ≤ Real.sqrt ‖stE.siteA j‖ := Real.sqrt_le_sqrt (hlegE.A_bounds j hjA).1
      have hG_le : ‖stE.fullRes i j‖ ≤
          (P.C_sp / P.c_A) * (1 + (torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar) := by
        have hprod : P.c_A ≤ Real.sqrt ‖stE.siteA i‖ * Real.sqrt ‖stE.siteA j‖ := by
          have h := mul_le_mul hAi hAj (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          rwa [Real.mul_self_sqrt P.hcA_pos.le] at h
        have hstep : P.c_A * ‖stE.fullRes i j‖ ≤
            Real.sqrt ‖stE.siteA i‖ * ‖stE.fullRes i j‖ * Real.sqrt ‖stE.siteA j‖ := by
          calc P.c_A * ‖stE.fullRes i j‖
              ≤ (Real.sqrt ‖stE.siteA i‖ * Real.sqrt ‖stE.siteA j‖) * ‖stE.fullRes i j‖ :=
                mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
            _ = Real.sqrt ‖stE.siteA i‖ * ‖stE.fullRes i j‖ * Real.sqrt ‖stE.siteA j‖ := by ring
        have h1 : P.c_A * ‖stE.fullRes i j‖ ≤ P.C_sp * (1 + (torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar) :=
          hstep.trans hsp
        rw [div_mul_eq_mul_div, le_div_iff₀ P.hcA_pos]; linarith only [h1]
      have hl1_3 : (1 + (torusL1Dist H.L i j : ℝ)) ≤ 3 * (1 + (torusLinfDist H.L i j : ℝ)) := by
        have h3r : (torusL1Dist H.L i j : ℝ) ≤ 3 * (torusLinfDist H.L i j : ℝ) := by
          exact_mod_cast Multiscale.torusL1Dist_le_three_mul_linf H.L i j
        linarith only [h3r]
      have hratio : (1 + (torusL1Dist H.L i j : ℝ)) ^ Freedman.betaPar *
          (1 + (torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar) ≤ 3 := by
        have hpos_inf : 0 < 1 + (torusLinfDist H.L i j : ℝ) := by positivity
        calc (1 + (torusL1Dist H.L i j : ℝ)) ^ Freedman.betaPar *
                (1 + (torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar)
            ≤ (3 * (1 + (torusLinfDist H.L i j : ℝ))) ^ Freedman.betaPar *
                (1 + (torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (by positivity) hl1_3 (by unfold Freedman.betaPar; norm_num))
                (Real.rpow_nonneg hpos_inf.le _)
          _ = (3 : ℝ) ^ Freedman.betaPar * ((1 + (torusLinfDist H.L i j : ℝ)) ^ Freedman.betaPar *
                (1 + (torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar)) := by
              rw [Real.mul_rpow (by norm_num) hpos_inf.le]; ring
          _ = (3 : ℝ) ^ Freedman.betaPar := by
              rw [← Real.rpow_add hpos_inf, add_neg_cancel, Real.rpow_zero, mul_one]
          _ ≤ (3 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold Freedman.betaPar; norm_num)
          _ = 3 := Real.rpow_one 3
      have hCr_nn : 0 ≤ P.C_r / (P.c_A * min 1 P.c_ell) :=
        div_nonneg (P.hcr_pos.le.trans P.hcr_le) (mul_pos P.hcA_pos (lt_min zero_lt_one P.hcell_pos)).le
      calc (1 + (torusL1Dist H.L i j : ℝ)) ^ Freedman.betaPar * ‖stE.fullRes i j‖
          ≤ (1 + (torusL1Dist H.L i j : ℝ)) ^ Freedman.betaPar *
              ((P.C_sp / P.c_A) * (1 + (torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar)) :=
            mul_le_mul_of_nonneg_left hG_le hwt_nn
        _ = (P.C_sp / P.c_A) * ((1 + (torusL1Dist H.L i j : ℝ)) ^ Freedman.betaPar *
              (1 + (torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar)) := by ring
        _ ≤ (P.C_sp / P.c_A) * 3 := mul_le_mul_of_nonneg_left hratio (by have := P.hCsp_ge1; have := P.hcA_pos; positivity)
        _ ≤ 3 * (P.C_sp / P.c_A) + P.C_r / (P.c_A * min 1 P.c_ell) := by linarith only [hCr_nn]
  have hAb : 3 * (P.C_sp / P.c_A) + P.C_r / (P.c_A * min 1 P.c_ell) + 2 ≤ heatEntryABound P :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hmul := mul_le_mul_of_nonneg_left htri hwt_nn
  rw [mul_add] at hmul
  have _ := ht_eq
  linarith only [hmul, hmain, hwt_err, hAb]

/-- Private helper: entry normalized row-4th bound `hG0_row4` on `heatNearSet inp`. -/
private lemma mkHeatEntry_G0_row4 (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool)
    (inp : HeatBoxInput H.L) (stE : GlobalStageState H.L) (hlegE : LegalStageBoundary P H η stE)
    (E : ℝ) (ht_eq : inp.t = stE.t) (ht1 : inp.t ≤ 1) (hA0_act : inp.A0 ⊆ stE.activeSet)
    {i : Torus3D H.L} (hi : i ∈ heatNearSet inp)
    (hvn : Traces.vecNorm (fun j : {u // u ∈ stE.activeSet} =>
      (if hi' : i ∈ inp.Q then if hj' : j.1 ∈ inp.Q then
          (cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hi'⟩ ⟨j.1, hj'⟩ else 0 else 0) -
        stE.fullRes i j.1) ≤ inp.t ^ (4950 : ℕ)) :
    Real.sqrt (Real.sqrt (inp.t ^ 2 * ∑ j ∈ inp.A0.attach,
      ‖(cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹
        ⟨i, inp.hA0_sub_Q (Finset.mem_filter.mp hi).1⟩
        ⟨j.1, inp.hA0_sub_Q j.2⟩‖ ^ 4)) ≤
      heatEntryABound P * (inp.t ^ (1 + Freedman.deltaPar)) ^ (1 / 4 : ℝ) := by
  have ht0 : 0 < inp.t := inp.ht_pos
  have hiA0 : i ∈ inp.A0 := (Finset.mem_filter.mp hi).1
  have hiQ : i ∈ inp.Q := inp.hA0_sub_Q hiA0
  have hiAE : i ∈ stE.activeSet := hA0_act hiA0
  let H_pow : ℝ := inp.t ^ (1 + Freedman.deltaPar)
  have hH_pos : 0 < H_pow := Real.rpow_pos_of_pos ht0 _
  let D_bd : ℝ := P.C_r / (P.c_A * min 1 P.c_ell)
  have hD_nn : 0 ≤ D_bd :=
    div_nonneg (P.hcr_pos.le.trans P.hcr_le) (mul_pos P.hcA_pos (lt_min zero_lt_one P.hcell_pos)).le
  have hres4 : inp.t ^ 2 * ∑ j ∈ inp.A0.attach, ‖stE.fullRes i j.1‖ ^ 4 ≤
      ((1 / P.c_A + D_bd) ^ 4) * H_pow := by
    have hdiag_G : ‖stE.fullRes i i‖ ≤ D_bd := fullRes_diag_le_of_legal P H η stE hlegE hiAE
    have hoff : inp.t ^ 2 * ∑ j ∈ inp.A0.attach, (if j.1 = i then (0 : ℝ) else ‖stE.fullRes i j.1‖ ^ 4) ≤
        (1 / P.c_A) ^ 4 * H_pow := by
      have hcap := hlegE.fourth_cap ⟨i, hiAE⟩
      rw [← ht_eq] at hcap
      have hsum_le : P.c_A ^ 4 * (inp.t ^ 2 * ∑ j ∈ inp.A0.attach,
          (if j.1 = i then (0 : ℝ) else ‖stE.fullRes i j.1‖ ^ 4)) ≤ stE.activeRowFourthSum ⟨i, hiAE⟩ := by
        unfold GlobalStageState.activeRowFourthSum
        rw [Finset.mul_sum, Finset.mul_sum]
        let S : Finset {u // u ∈ stE.activeSet} := Finset.univ.filter fun u => u.1 ∈ inp.A0
        have hbij : ∑ j ∈ inp.A0.attach, P.c_A ^ 4 * (inp.t ^ 2 *
              (if j.1 = i then (0 : ℝ) else ‖stE.fullRes i j.1‖ ^ 4)) =
            ∑ u ∈ S, P.c_A ^ 4 * (inp.t ^ 2 * (if u.1 = i then (0 : ℝ) else ‖stE.fullRes i u.1‖ ^ 4)) :=
          Finset.sum_bij (fun j _ => (⟨j.1, hA0_act j.2⟩ : {u // u ∈ stE.activeSet}))
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
            (fun _ _ _ _ h => Subtype.ext (by simpa using h))
            (fun u hu => ⟨⟨u.1, (Finset.mem_filter.mp hu).2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
            (fun _ _ => rfl)
        rw [hbij]
        refine (Finset.sum_le_sum fun u _ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun u _ _ => by split_ifs <;> positivity)
        by_cases hui : u.1 = i
        · have heq : u = ⟨i, hiAE⟩ := Subtype.ext hui
          simp [heq]
        · have hne1 : u ≠ ⟨i, hiAE⟩ := fun h => hui (congrArg Subtype.val h)
          have hne2 : (⟨i, hiAE⟩ : {u // u ∈ stE.activeSet}) ≠ u := Ne.symm hne1
          simp only [hui, hne1, ↓reduceIte, GlobalStageState.activeF, GlobalStageState.activeK, hne2,
            ← ht_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, mul_pow]
          have hAi2 : P.c_A ^ 2 ≤ ‖stE.siteA i‖ ^ 2 := pow_le_pow_left₀ P.hcA_pos.le (hlegE.A_bounds i hiAE).1 2
          have hAu2 : P.c_A ^ 2 ≤ ‖stE.siteA u.1‖ ^ 2 := pow_le_pow_left₀ P.hcA_pos.le (hlegE.A_bounds u.1 u.2).1 2
          have hA4 : P.c_A ^ 4 ≤ ‖stE.siteA i‖ ^ 2 * ‖stE.siteA u.1‖ ^ 2 := by
            have h := mul_le_mul hAi2 hAu2 (sq_nonneg _) (sq_nonneg _); rwa [← pow_add] at h
          have hring : P.c_A ^ 4 * (inp.t ^ 2 * ‖stE.fullRes i u.1‖ ^ 4) =
              P.c_A ^ 4 * (inp.t ^ 2 * (‖stE.fullRes i u.1‖ ^ 2) ^ 2) := by ring
          have hring2 : inp.t ^ 2 * ‖stE.siteA i‖ ^ 2 * (‖stE.fullRes i u.1‖ ^ 2) ^ 2 * ‖stE.siteA u.1‖ ^ 2 =
              (‖stE.siteA i‖ ^ 2 * ‖stE.siteA u.1‖ ^ 2) * (inp.t ^ 2 * (‖stE.fullRes i u.1‖ ^ 2) ^ 2) := by ring
          rw [hring, hring2]; exact mul_le_mul_of_nonneg_right hA4 (by positivity)
      have hle1 := hsum_le.trans (hcap.trans (by linarith only [hH_pos] : (3 / 4 : ℝ) * H_pow ≤ H_pow))
      rw [div_pow, one_pow, one_div_mul_eq_div, le_div_iff₀ (pow_pos P.hcA_pos 4)]
      linarith only [hle1]
    have hdiag_term : inp.t ^ 2 * ‖stE.fullRes i i‖ ^ 4 ≤ D_bd ^ 4 * H_pow := by
      have ht2 : inp.t ^ 2 ≤ H_pow := by
        rw [show inp.t ^ 2 = inp.t ^ (2 : ℝ) by rw [← Real.rpow_natCast]; norm_num]
        exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar; norm_num)
      calc inp.t ^ 2 * ‖stE.fullRes i i‖ ^ 4
          ≤ H_pow * D_bd ^ 4 := mul_le_mul ht2 (pow_le_pow_left₀ (norm_nonneg _) hdiag_G 4) (by positivity) hH_pos.le
        _ = D_bd ^ 4 * H_pow := mul_comm _ _
    have hsplit : ∑ j ∈ inp.A0.attach, ‖stE.fullRes i j.1‖ ^ 4 =
        (∑ j ∈ inp.A0.attach, if j.1 = i then (0 : ℝ) else ‖stE.fullRes i j.1‖ ^ 4) + ‖stE.fullRes i i‖ ^ 4 := by
      have heq : ∑ j ∈ inp.A0.attach, ‖stE.fullRes i j.1‖ ^ 4 =
          (∑ j ∈ inp.A0.attach, if j.1 = i then (0 : ℝ) else ‖stE.fullRes i j.1‖ ^ 4) +
          (∑ j ∈ inp.A0.attach, if j.1 = i then ‖stE.fullRes i j.1‖ ^ 4 else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by by_cases h : j.1 = i <;> simp [h]
      rw [heq]
      have hsing : ∑ j ∈ inp.A0.attach, (if j.1 = i then ‖stE.fullRes i j.1‖ ^ 4 else 0) =
          ‖stE.fullRes i i‖ ^ 4 := by
        rw [Finset.sum_eq_single (⟨i, hiA0⟩ : {x // x ∈ inp.A0})
          (fun j _ hne => ite_eq_right fun h => hne (Subtype.ext h)) (fun h => absurd (Finset.mem_attach _ _) h)]
        simp
      rw [hsing]
    have hpow4_add : (1 / P.c_A) ^ 4 + D_bd ^ 4 ≤ (1 / P.c_A + D_bd) ^ 4 := by
      have ha : 0 ≤ 1 / P.c_A := by have := P.hcA_pos; positivity
      have h1 : (1 / P.c_A + D_bd) ^ 4 =
          (1 / P.c_A) ^ 4 + 4 * (1 / P.c_A) ^ 3 * D_bd +
          6 * (1 / P.c_A) ^ 2 * D_bd ^ 2 + 4 * (1 / P.c_A) * D_bd ^ 3 + D_bd ^ 4 := by ring
      have hnn1 : 0 ≤ 4 * (1 / P.c_A) ^ 3 * D_bd := by positivity
      have hnn2 : 0 ≤ 6 * (1 / P.c_A) ^ 2 * D_bd ^ 2 := by positivity
      have hnn3 : 0 ≤ 4 * (1 / P.c_A) * D_bd ^ 3 := by positivity
      linarith only [h1, hnn1, hnn2, hnn3]
    rw [hsplit, mul_add]
    exact (by linarith only [hoff, hdiag_term] : _ ≤ ((1 / P.c_A) ^ 4 + D_bd ^ 4) * H_pow).trans
      (mul_le_mul_of_nonneg_right hpow4_add hH_pos.le)
  have herr4 : inp.t ^ 2 * ∑ j ∈ inp.A0.attach,
      ‖(cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hiQ⟩ ⟨j.1, inp.hA0_sub_Q j.2⟩ -
        stE.fullRes i j.1‖ ^ 4 ≤ H_pow := by
    have hsq_sum : ∑ j ∈ inp.A0.attach,
        ‖(cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hiQ⟩ ⟨j.1, inp.hA0_sub_Q j.2⟩ -
          stE.fullRes i j.1‖ ^ 2 ≤ (inp.t ^ (4950 : ℕ)) ^ 2 := by
      have h2 := pow_le_pow_left₀ (Traces.vecNorm_nonneg _) hvn 2
      rw [Traces.vecNorm_sq] at h2
      refine le_trans ?_ h2
      unfold Traces.vecNormSq
      rw [Finset.sum_coe_sort stE.activeSet (fun x =>
        ‖(if hi' : i ∈ inp.Q then if hj' : x ∈ inp.Q then
            (cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hi'⟩ ⟨x, hj'⟩ else 0 else 0) - stE.fullRes i x‖ ^ 2)]
      rw [show ∑ j ∈ inp.A0.attach,
          ‖(cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hiQ⟩ ⟨j.1, inp.hA0_sub_Q j.2⟩ - stE.fullRes i j.1‖ ^ 2 =
          ∑ x ∈ inp.A0, ‖(if hi' : i ∈ inp.Q then if hj' : x ∈ inp.Q then
              (cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hi'⟩ ⟨x, hj'⟩ else 0 else 0) - stE.fullRes i x‖ ^ 2 by
        rw [← Finset.sum_attach inp.A0]
        exact Finset.sum_congr rfl fun j _ => by simp [hiQ, inp.hA0_sub_Q j.2]]
      exact Finset.sum_le_sum_of_subset_of_nonneg hA0_act fun _ _ _ => sq_nonneg _
    have hp4_le : ∑ j ∈ inp.A0.attach,
        ‖(cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hiQ⟩ ⟨j.1, inp.hA0_sub_Q j.2⟩ -
          stE.fullRes i j.1‖ ^ 4 ≤ (inp.t ^ (4950 : ℕ)) ^ 4 := by
      have h1 : ∀ j ∈ inp.A0.attach,
          ‖(cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hiQ⟩ ⟨j.1, inp.hA0_sub_Q j.2⟩ -
            stE.fullRes i j.1‖ ^ 4 ≤
          (inp.t ^ (4950 : ℕ)) ^ 2 *
            ‖(cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hiQ⟩ ⟨j.1, inp.hA0_sub_Q j.2⟩ -
              stE.fullRes i j.1‖ ^ 2 := fun j hj => by
        have hsq : ‖(cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hiQ⟩ ⟨j.1, inp.hA0_sub_Q j.2⟩ -
            stE.fullRes i j.1‖ ^ 2 ≤ (inp.t ^ (4950 : ℕ)) ^ 2 :=
          (Finset.single_le_sum (f := fun u : {x // x ∈ inp.A0} =>
            ‖(cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hiQ⟩ ⟨u.1, inp.hA0_sub_Q u.2⟩ -
              stE.fullRes i u.1‖ ^ 2) (fun _ _ => sq_nonneg _) hj).trans hsq_sum
        calc _ = ‖_‖ ^ 2 * ‖_‖ ^ 2 := by ring
          _ ≤ (inp.t ^ (4950 : ℕ)) ^ 2 * ‖_‖ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      calc ∑ j ∈ inp.A0.attach, ‖_‖ ^ 4
          ≤ ∑ j ∈ inp.A0.attach, (inp.t ^ (4950 : ℕ)) ^ 2 * ‖_‖ ^ 2 := Finset.sum_le_sum h1
        _ = (inp.t ^ (4950 : ℕ)) ^ 2 * ∑ j ∈ inp.A0.attach, ‖_‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (inp.t ^ (4950 : ℕ)) ^ 2 * (inp.t ^ (4950 : ℕ)) ^ 2 := mul_le_mul_of_nonneg_left hsq_sum (sq_nonneg _)
        _ = (inp.t ^ (4950 : ℕ)) ^ 4 := by ring
    have hpow_le : inp.t ^ 2 * (inp.t ^ (4950 : ℕ)) ^ 4 ≤ H_pow := by
      have heq : inp.t ^ 2 * (inp.t ^ (4950 : ℕ)) ^ 4 = inp.t ^ (19802 : ℝ) := by
        rw [← pow_mul, ← pow_add, ← Real.rpow_natCast]; norm_num
      rw [heq]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.deltaPar; norm_num)
    exact (mul_le_mul_of_nonneg_left hp4_le (sq_nonneg inp.t)).trans hpow_le
  have htot4 : inp.t ^ 2 * ∑ j ∈ inp.A0.attach,
      ‖(cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hiQ⟩ ⟨j.1, inp.hA0_sub_Q j.2⟩‖ ^ 4 ≤
      (heatEntryABound P) ^ 4 * H_pow := by
    have hpt4 : ∀ j ∈ inp.A0.attach,
        ‖(cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hiQ⟩ ⟨j.1, inp.hA0_sub_Q j.2⟩‖ ^ 4 ≤
        8 * ‖stE.fullRes i j.1‖ ^ 4 +
        8 * ‖(cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hiQ⟩ ⟨j.1, inp.hA0_sub_Q j.2⟩ -
          stE.fullRes i j.1‖ ^ 4 := fun j _ => by
      set a := ‖stE.fullRes i j.1‖
      set b := ‖(cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hiQ⟩ ⟨j.1, inp.hA0_sub_Q j.2⟩ - stE.fullRes i j.1‖
      have htri : ‖(cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hiQ⟩ ⟨j.1, inp.hA0_sub_Q j.2⟩‖ ≤ a + b := by
        have h := norm_add_le (stE.fullRes i j.1)
          ((cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hiQ⟩ ⟨j.1, inp.hA0_sub_Q j.2⟩ - stE.fullRes i j.1)
        rwa [add_sub_cancel] at h
      have h4 := pow_le_pow_left₀ (norm_nonneg _) htri 4
      have h8 : (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
        have h2 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith only [sq_nonneg (a - b)]
        have h24 : ((a + b) ^ 2) ^ 2 ≤ (2 * a ^ 2 + 2 * b ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
        have h48 : (2 * a ^ 2 + 2 * b ^ 2) ^ 2 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by nlinarith only [sq_nonneg (a ^ 2 - b ^ 2)]
        linarith only [h24, h48, show ((a + b) ^ 2) ^ 2 = (a + b) ^ 4 by ring]
      exact h4.trans h8
    have hsum4 : inp.t ^ 2 * ∑ j ∈ inp.A0.attach,
        ‖(cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hiQ⟩ ⟨j.1, inp.hA0_sub_Q j.2⟩‖ ^ 4 ≤
        (8 * (1 / P.c_A + D_bd) ^ 4 + 8) * H_pow := by
      have h1 := Finset.sum_le_sum hpt4
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg inp.t)
      linarith only [h2, hres4, herr4]
    have hC4 : 8 * (1 / P.c_A + D_bd) ^ 4 + 8 ≤ (heatEntryABound P) ^ 4 := by
      have hAb : 2 / P.c_A + 2 * D_bd + 2 ≤ heatEntryABound P :=
        (le_max_right _ _).trans (le_max_right _ _)
      set u := 1 / P.c_A + D_bd
      have hu : 0 ≤ u := by have := P.hcA_pos; dsimp only [u]; positivity
      have h2u : 2 * u + 2 ≤ heatEntryABound P := by
        have hr : 2 * (1 / P.c_A + D_bd) = 2 / P.c_A + 2 * D_bd := by ring
        dsimp only [u]; linarith only [hAb, hr]
      have hpow := pow_le_pow_left₀ (by linarith only [hu]) h2u 4
      have hexp : (2 * u + 2) ^ 4 = 16 * u ^ 4 + 64 * u ^ 3 + 96 * u ^ 2 + 64 * u + 16 := by ring
      have hu4 : 0 ≤ u ^ 4 := pow_nonneg hu 4
      have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu 3
      have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
      linarith only [hpow, hexp, hu, hu2, hu3, hu4]
    exact hsum4.trans (mul_le_mul_of_nonneg_right hC4 hH_pos.le)
  have hAb_nn : 0 ≤ heatEntryABound P := (one_le_heatEntryABound P).trans' zero_le_one
  have hsq1 : Real.sqrt (inp.t ^ 2 * ∑ j ∈ inp.A0.attach,
      ‖(cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hiQ⟩ ⟨j.1, inp.hA0_sub_Q j.2⟩‖ ^ 4) ≤
      (heatEntryABound P) ^ 2 * Real.sqrt H_pow := by
    refine (Real.sqrt_le_sqrt htot4).trans_eq ?_
    rw [Real.sqrt_mul (pow_nonneg hAb_nn 4),
      show (heatEntryABound P) ^ 4 = ((heatEntryABound P) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  refine (Real.sqrt_le_sqrt hsq1).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hAb_nn, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hH_pos.le]
  dsimp only [H_pow]; norm_num

/-- Private helper: entry exterior coupled defect bound `hG0_defect` on `heatNearSet inp \ inp.B`. -/
private lemma mkHeatEntry_G0_defect (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool)
    (inp : HeatBoxInput H.L) (stE : GlobalStageState H.L) (hlegE : LegalStageBoundary P H η stE)
    (E : ℝ) (ht_eq : inp.t = stE.t) (ht1 : inp.t ≤ 1)
    (hprec_half : inp.t ^ (5000 : ℕ) ≤ P.c_r / 2)
    (hdef_sm : (P.C_A + 1) * inp.t ^ (4950 : ℕ) +
      (2 * P.M_aux + 3 * P.C_r + 2) * (P.C_r / P.c_A + 2) * inp.t ^ (5000 : ℕ) ≤ inp.t / 2)
    {x : Torus3D H.L} (hx : x ∈ heatNearSet inp \ inp.B)
    (hxA : x ∈ stE.activeSet) (hcoup : (stE.site x).kind = .coupled)
    (hb_eq : inp.b_ext x = (stE.site x).a) (hr_eq : inp.r_ext x = (stE.site x).rStored)
    (hpt : ‖(cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹
      ⟨x, inp.hA0_sub_Q (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1⟩
      ⟨x, inp.hA0_sub_Q (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1⟩ - stE.fullRes x x‖ ≤
      inp.t ^ (4950 : ℕ)) :
    ‖heatDefect (inp.b_ext x) inp.t (inp.r_ext x)
      ((cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹
        ⟨x, inp.hA0_sub_Q (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1⟩
        ⟨x, inp.hA0_sub_Q (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1⟩)‖ ≤ inp.t := by
  have ht0 : 0 < inp.t := inp.ht_pos
  have hxQ : x ∈ inp.Q := inp.hA0_sub_Q (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
  set a : ℝ := inp.b_ext x
  set r0 : ℂ := (stE.site x).rExact
  set r1 : ℂ := inp.r_ext x
  set G0 : ℂ := stE.fullRes x x
  set G1 : ℂ := (cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨x, hxQ⟩ ⟨x, hxQ⟩
  have hU0 : heatDefect a inp.t r0 G0 = 0 := by
    have hU := hlegE.exact_reset x hxA
    unfold GlobalStageState.siteU at hU
    rw [ite_eq_left hcoup, ← ht_eq, ← hb_eq] at hU
    exact hU
  have hdiff_id : heatDefect a inp.t r1 G1 =
      heatA a inp.t r1 * (G1 - G0) + (heatA a inp.t r1 - heatA a inp.t r0) * G0 - (r1 - r0) := by
    have h0 : heatA a inp.t r0 * G0 = r0 := sub_eq_zero.mp hU0
    unfold heatDefect; linear_combination h0
  have ha_bd : |a| ≤ P.M_aux := hb_eq ▸ hlegE.a_bound x hxA
  have hr0_bd : ‖r0‖ ≤ P.C_r := (hlegE.r_bounds x hxA).2.2
  have hr_diff : ‖r1 - r0‖ ≤ inp.t ^ (5000 : ℕ) := by rw [ht_eq]; exact hr_eq ▸ hlegE.stored_prec x hxA
  have hr1_bd : ‖r1‖ ≤ 2 * P.C_r := by
    have h1 := norm_add_le r0 (r1 - r0); rw [add_sub_cancel] at h1
    linarith only [h1, hr0_bd, hr_diff, hprec_half, P.hcr_pos, P.hcr_le]
  have hG0_bd : ‖G0‖ ≤ P.C_r / P.c_A := by
    have hAG : stE.siteA x * stE.fullRes x x = r0 := by
      have hU := hlegE.exact_reset x hxA
      unfold GlobalStageState.siteU at hU; unfold GlobalStageState.siteA
      rw [ite_eq_left hcoup] at hU ⊢; exact sub_eq_zero.mp hU
    have hmul : ‖stE.siteA x‖ * ‖G0‖ = ‖r0‖ := by rw [← norm_mul, hAG]
    have h1 : P.c_A * ‖G0‖ ≤ P.C_r := by
      calc P.c_A * ‖G0‖ ≤ ‖stE.siteA x‖ * ‖G0‖ := mul_le_mul_of_nonneg_right (hlegE.A_bounds x hxA).1 (norm_nonneg _)
        _ = ‖r0‖ := hmul
        _ ≤ P.C_r := hr0_bd
    exact (le_div_iff₀ P.hcA_pos).mpr (by linarith only [h1])
  have hAdiff : ‖heatA a inp.t r1 - heatA a inp.t r0‖ ≤ (2 * P.M_aux + 3 * P.C_r) * inp.t ^ (5000 : ℕ) := by
    have hfac : heatA a inp.t r1 - heatA a inp.t r0 =
        (2 * (a : ℂ) - (inp.t : ℂ) * (r1 + r0)) * (r1 - r0) := by unfold heatA; ring
    rw [hfac, norm_mul]
    have h1 : ‖2 * (a : ℂ) - (inp.t : ℂ) * (r1 + r0)‖ ≤ 2 * P.M_aux + 3 * P.C_r := by
      have htri := norm_sub_le (2 * (a : ℂ)) ((inp.t : ℂ) * (r1 + r0))
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
        show ‖(2 : ℂ)‖ = 2 by norm_num] at htri
      have hmul := mul_le_mul_of_nonneg_left (norm_add_le r1 r0) ht0.le
      have hrsum : inp.t * (‖r1‖ + ‖r0‖) ≤ 3 * P.C_r := by nlinarith only [hr1_bd, hr0_bd, ht0, ht1, norm_nonneg r1, norm_nonneg r0]
      linarith only [htri, hmul, ha_bd, hrsum]
    exact mul_le_mul h1 hr_diff (norm_nonneg _) (by linarith only [P.hMaux_pos, P.hcr_pos, P.hcr_le])
  have hA0_bd : ‖heatA a inp.t r0‖ ≤ P.C_A := by
    have heq : heatA a inp.t r0 = stE.siteA x := by
      unfold GlobalStageState.siteA; rw [ite_eq_left hcoup, ← ht_eq, ← hb_eq]; rfl
    rw [heq]; exact (hlegE.A_bounds x hxA).2.1
  have hCA_nn : 0 ≤ P.C_A + 1 := by linarith only [P.hcA_pos, P.hcA_le]
  have hG_nn : 0 ≤ P.C_r / P.c_A := div_nonneg (P.hcr_pos.le.trans P.hcr_le) P.hcA_pos.le
  have hM_nn : 0 ≤ 2 * P.M_aux + 3 * P.C_r := by linarith only [P.hMaux_pos, P.hcr_pos, P.hcr_le]
  have hpow_nn : 0 ≤ inp.t ^ (5000 : ℕ) := pow_nonneg ht0.le 5000
  have hA1_bd : ‖heatA a inp.t r1‖ ≤ P.C_A + 1 := by
    have h1 := norm_add_le (heatA a inp.t r0) (heatA a inp.t r1 - heatA a inp.t r0)
    rw [add_sub_cancel] at h1
    have hsmall : (2 * P.M_aux + 3 * P.C_r) * inp.t ^ (5000 : ℕ) ≤ 1 := by
      have hterm1_nn : 0 ≤ (P.C_A + 1) * inp.t ^ (4950 : ℕ) := mul_nonneg hCA_nn (pow_nonneg ht0.le 4950)
      have h2 : (2 * P.M_aux + 3 * P.C_r) * inp.t ^ (5000 : ℕ) ≤
          (2 * P.M_aux + 3 * P.C_r + 2) * (P.C_r / P.c_A + 2) * inp.t ^ (5000 : ℕ) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hM_nn, hG_nn]) hpow_nn
      linarith only [h2, hdef_sm, hterm1_nn, ht1]
    linarith only [h1, hA0_bd, hAdiff, hsmall]
  rw [hdiff_id]
  have htri1 := norm_sub_le (heatA a inp.t r1 * (G1 - G0) + (heatA a inp.t r1 - heatA a inp.t r0) * G0) (r1 - r0)
  have htri2 := norm_add_le (heatA a inp.t r1 * (G1 - G0)) ((heatA a inp.t r1 - heatA a inp.t r0) * G0)
  rw [norm_mul, norm_mul] at htri2
  have ht1' : ‖heatA a inp.t r1‖ * ‖G1 - G0‖ ≤ (P.C_A + 1) * inp.t ^ (4950 : ℕ) :=
    mul_le_mul hA1_bd hpt (norm_nonneg _) hCA_nn
  have ht2' : ‖heatA a inp.t r1 - heatA a inp.t r0‖ * ‖G0‖ ≤
      (2 * P.M_aux + 3 * P.C_r) * inp.t ^ (5000 : ℕ) * (P.C_r / P.c_A) :=
    mul_le_mul hAdiff hG0_bd (norm_nonneg _) (mul_nonneg hM_nn hpow_nn)
  have hcomb : (2 * P.M_aux + 3 * P.C_r) * inp.t ^ (5000 : ℕ) * (P.C_r / P.c_A) + inp.t ^ (5000 : ℕ) ≤
      (2 * P.M_aux + 3 * P.C_r + 2) * (P.C_r / P.c_A + 2) * inp.t ^ (5000 : ℕ) := by
    nlinarith only [hM_nn, hG_nn, hpow_nn]
  linarith only [htri1, htri2, ht1', ht2', hr_diff, hcomb, hdef_sm, ht0]

/-- Private helper: cut-box entry geometry & diameter/metric bounds. -/
private lemma mkHeatEntry_geom (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool)
    (s : ℕ) (hclear : s + 1 ≤ H.J_clear) (B : Finset (Torus3D H.L))
    (st₀ : GlobalStageState H.L) (hleg₀ : LegalStageBoundary P H η st₀) (hst₀_stage : st₀.stage = s + 1)
    (hB_mem : B ∈ eligibleSmallComponents st₀ (clearingRConn st₀.t))
    (ht_ok : HeatEntryClockOK P st₀.t)
    (inp : HeatBoxInput H.L)
    (hQ_eq : inp.Q = clearingCutBox H.L st₀.terminalSet B (clearingRInner st₀.t))
    (hA0_eq : inp.A0 = inp.Q ∩ st₀.activeSet)
    (hB_eq : inp.B = B) (ht_inp : inp.t = st₀.t) :
    (∀ x ∈ inp.Q, ∀ y ∈ inp.Q, (torusL1Dist H.L x y : ℝ) ≤ inp.t ^ (-10 : ℝ)) ∧
    inp.t ^ (-10 : ℝ) < (H.L : ℝ) ∧
    4 * (Nat.ceil (2 * (P.C_met * st₀.t ^ (-(103 / 100 : ℝ)))) + 2) + 2 < H.L ∧
    (∀ b ∈ inp.B, ∀ x : Torus3D H.L, (torusL1Dist H.L x b : ℝ) ≤ 2 * inp.t ^ (-4 : ℝ) → x ∈ inp.Q) ∧
    (∀ x ∈ inp.Q, x ∉ inp.A0 → ∀ w : Torus3D H.L, torusAdj H.L x w → w ∈ inp.Q) ∧
    (∀ x z : Torus3D H.L, (1 / 2 : ℝ) * (torusL1Dist H.L x z : ℝ) -
      P.C_met * inp.t ^ (-(103 / 100 : ℝ)) ≤ collapsedDist H.L (inp.Q \ inp.A0) x z) := by
  have ht0 : 0 < st₀.t := hleg₀.t_eq ▸ H.clock_pos st₀.stage
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  rcases ht_ok with ⟨ht_q, _, _, hmet_le, _, _, _, hdiam_t, _, _, _, _⟩
  have hpad : ∀ x ∈ clearingCutBox H.L st₀.terminalSet B (clearingRInner st₀.t),
      ∃ b ∈ B, torusL1Dist H.L x b ≤ clearingRPad P st₀.t :=
    clearingCutBox_pad_radius st₀.terminalSet B (clearingRInner st₀.t) (fun x y => hleg₀.collapsed_metric x y)
  have hL_gt_m10 : st₀.t ^ (-10 : ℝ) < (H.L : ℝ) := by
    have htf0 : 0 < H.clock H.m := H.clock_pos H.m
    have htf_le : H.clock H.m ≤ st₀.t ^ 2 := by
      rw [hleg₀.t_eq]; exact H.clock_final_le_sq_of_le_J (hst₀_stage ▸ hclear)
    have htm_lt1 : H.clock H.m < 1 := by
      have h1 : H.clock H.m = H.clock 0 * P.q ^ H.m := by unfold HorizonConfig.clock Replay.clockM; simp
      have h2 := H.hqm_le; have h3 : H.clock 0 ≤ 1 := H.ht0_le1; have h4 := (H.clock_pos 0).le
      nlinarith only [h1, h2, h3, h4]
    have hpow1 : st₀.t ^ (-10 : ℝ) ≤ (H.clock H.m) ^ (-5 : ℝ) := by
      have h2 : (H.clock H.m) ^ (5 : ℝ) ≤ (st₀.t ^ (2 : ℝ)) ^ (5 : ℝ) :=
        Real.rpow_le_rpow htf0.le (by simpa using htf_le) (by norm_num)
      rw [← Real.rpow_mul ht0.le, show (2 : ℝ) * 5 = 10 by norm_num] at h2
      rw [Real.rpow_neg ht0.le, Real.rpow_neg htf0.le]
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos ht0 _) (Real.rpow_pos_of_pos htf0 _)).mpr h2
    exact (hpow1.trans_lt (Real.rpow_lt_rpow_of_exponent_gt htf0 htm_lt1 (by norm_num))).trans_le H.hL_ge_tm20
  refine ⟨fun x hx y hy => ?_, ht_inp ▸ hL_gt_m10, ?_, fun b hb x hxb => ?_, fun x hxQ hxnotA0 w hadj => ?_, fun x z => ?_⟩
  · rw [hQ_eq] at hx hy; rw [ht_inp]
    have hdiam := (clearingCutBox_card_and_diam st₀.terminalSet B (clearingRInner st₀.t)
      (clearingRPad P st₀.t) ((B.card - 1) * clearingRConn st₀.t) hpad
      (pendComp_diam_le (Finset.mem_filter.mp hB_mem).1)).2 x hx y hy
    have h1 : (torusL1Dist H.L x y : ℝ) ≤ 2 * (clearingRPad P st₀.t : ℝ) + (B.card : ℝ) * (clearingRConn st₀.t : ℝ) := by
      exact_mod_cast hdiam.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)
    have hB_le : (B.card : ℝ) ≤ st₀.t ^ (-Freedman.nuPar) := (Finset.mem_filter.mp hB_mem).2
    have hR_le : (clearingRConn st₀.t : ℝ) ≤ st₀.t ^ (-8 : ℝ) := Nat.floor_le (Real.rpow_nonneg ht0.le (-8 : ℝ))
    have hmul := mul_le_mul hB_le hR_le (Nat.cast_nonneg _) (Real.rpow_nonneg ht0.le (-Freedman.nuPar))
    linarith only [h1, hmul, hdiam_t]
  · have h256 : (256 : ℝ) ≤ st₀.t ^ (-4 : ℝ) := by
      have h1 : (4 : ℝ) ≤ st₀.t⁻¹ := by rw [le_inv_comm₀ (by norm_num) ht0]; norm_num; exact ht_q
      have h2 := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 4)
      rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le] at h2
      linarith only [h2, show (4 : ℝ) ^ (4 : ℝ) = 256 by norm_num]
    have h1 : (4 * (Nat.ceil (2 * (P.C_met * st₀.t ^ (-(103 / 100 : ℝ)))) + 2) + 2 : ℝ) < (H.L : ℝ) := by
      have hc := (Nat.ceil_lt_add_one (show 0 ≤ 2 * (P.C_met * st₀.t ^ (-(103 / 100 : ℝ))) by
        have := P.hCmet_pos; positivity)).le
      have hr : 8 * st₀.t ^ (-4 : ℝ) ≤ (clearingRPad P st₀.t : ℝ) := by
        have hcast : (clearingRInner st₀.t : ℝ) ≤ (clearingRPad P st₀.t : ℝ) := by exact_mod_cast Nat.le_add_right _ _
        exact (Nat.le_ceil (8 * st₀.t ^ (-4 : ℝ))).trans hcast
      have hprod_nn : 0 ≤ st₀.t ^ (-Freedman.nuPar) * st₀.t ^ (-8 : ℝ) :=
        mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.rpow_nonneg ht0.le _)
      linarith only [hc, hmet_le, h256, hr, hdiam_t, hprod_nn, hL_gt_m10]
    exact_mod_cast h1
  · rw [hQ_eq]; rw [hB_eq] at hb; rw [ht_inp] at hxb
    have hxb_nat : torusL1Dist H.L x b ≤ clearingRInner st₀.t := by
      have h1 : (torusL1Dist H.L x b : ℝ) ≤ (clearingRInner st₀.t : ℝ) :=
        hxb.trans ((by linarith [Real.rpow_nonneg ht0.le (-4 : ℝ)] : 2 * st₀.t ^ (-4 : ℝ) ≤ 8 * st₀.t ^ (-4 : ℝ)).trans (Nat.le_ceil _))
      exact_mod_cast h1
    exact l1Nbhd_subset_clearingCutBox st₀.terminalSet B (clearingRInner st₀.t)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, b, hb, hxb_nat⟩)
  · rw [hQ_eq] at hxQ ⊢
    have hxT : x ∈ st₀.terminalSet := by
      rw [st₀.terminalSet_eq_compl_activeSet, Finset.mem_compl]
      exact fun hxA => hxnotA0 (hA0_eq ▸ Finset.mem_inter.mpr ⟨hQ_eq ▸ hxQ, hxA⟩)
    exact (clearingCutBox_no_cut_term hL3 st₀.terminalSet B (clearingRInner st₀.t)).1 x hxQ hxT w hadj
  · have hsub : inp.Q \ inp.A0 ⊆ st₀.terminalSet := fun u hu => by
      rcases Finset.mem_sdiff.mp hu with ⟨huQ, huA0⟩
      rw [st₀.terminalSet_eq_compl_activeSet, Finset.mem_compl]
      exact fun huA => huA0 (hA0_eq ▸ Finset.mem_inter.mpr ⟨huQ, huA⟩)
    rw [ht_inp]; linarith only [hleg₀.collapsed_metric x z, collapsedDist_mono_subset hL3 hsub x z]

/-- Private helper: diagonal entry bounds (`hy0_bd`, `hreal_T0`, `hdamp_A0`, `hb_ext`, `hr_ext`). -/
private lemma mkHeatEntry_diag (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool)
    (st₀ : GlobalStageState H.L) (hleg₀ : LegalStageBoundary P H η st₀)
    (hprec_half : st₀.t ^ (5000 : ℕ) ≤ P.c_r / 2)
    (inp : HeatBoxInput H.L) (hA0_eq : inp.A0 = inp.Q ∩ st₀.activeSet)
    (hy0_eq : inp.y0 = st₀.storedDiag) (ht_inp : inp.t = st₀.t) (hlam_inp : inp.lam = H.lam)
    (hb_inp : inp.b_ext = fun x => (st₀.site x).a) (hr_inp : inp.r_ext = fun x => (st₀.site x).rStored)
    (hnear_coupled : ∀ x ∈ heatNearSet inp \ inp.B, (st₀.site x).kind = .coupled) :
    (∀ x ∈ inp.Q, ‖inp.y0 x‖ ≤ heatEntryCin P) ∧
    (∀ x ∈ inp.Q, x ∉ inp.A0 → (inp.y0 x).im = 0) ∧
    (∀ x ∈ inp.A0, heatEntryCD P * inp.t ≤ -(inp.y0 x).im ∧ -(inp.y0 x).im ≤ heatEntryCin P * inp.t) ∧
    (∀ x ∈ heatNearSet inp \ inp.B, inp.b_ext x ^ 2 + inp.t = inp.lam ^ 2) ∧
    (∀ x ∈ heatNearSet inp \ inp.B, ‖inp.r_ext x‖ ≤ heatEntryCin P ∧ heatEntryCD P ≤ (inp.r_ext x).im ∧
      inp.y0 x = (inp.b_ext x : ℂ) - (inp.t : ℂ) * inp.r_ext x) := by
  have ht0 : 0 < st₀.t := hleg₀.t_eq ▸ H.clock_pos st₀.stage
  have ht1 : st₀.t ≤ 1 := hleg₀.t_eq ▸ H.clock_le_one st₀.stage
  refine ⟨fun x _ => ?_, fun x hxQ hxnotA0 => ?_, fun x hxA0 => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hy0_eq]
    have hCin_Mr : P.M_aux + 2 * P.C_r ≤ heatEntryCin P := (le_max_left _ _).trans (le_max_right _ _)
    have hCin_s : P.σ + 1 ≤ heatEntryCin P := (le_max_right _ _).trans (le_max_right _ _)
    by_cases hxA : x ∈ st₀.activeSet
    · have hne : (st₀.site x).kind ≠ .terminal := (Finset.mem_filter.mp hxA).2
      have ha : |(st₀.site x).a| ≤ P.M_aux := hleg₀.a_bound x hxA
      have hr : ‖(st₀.site x).rStored‖ ≤ 2 * P.C_r := by
        have h1 := norm_add_le ((st₀.site x).rExact) ((st₀.site x).rStored - (st₀.site x).rExact)
        rw [add_sub_cancel] at h1
        linarith only [h1, (hleg₀.r_bounds x hxA).2.2, hleg₀.stored_prec x hxA, hprec_half, P.hcr_pos, P.hcr_le]
      have hy_eq : st₀.storedDiag x = ((st₀.site x).a : ℂ) - (st₀.t : ℂ) * (st₀.site x).rStored := by
        unfold GlobalStageState.storedDiag; cases hk : (st₀.site x).kind <;> [rfl; rfl; exact absurd hk hne]
      rw [hy_eq]
      have htri : ‖((st₀.site x).a : ℂ) - (st₀.t : ℂ) * (st₀.site x).rStored‖ ≤
          |(st₀.site x).a| + st₀.t * ‖(st₀.site x).rStored‖ := by
        refine (norm_sub_le _ _).trans_eq ?_; simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      have htr : st₀.t * ‖(st₀.site x).rStored‖ ≤ 2 * P.C_r := by nlinarith only [hr, ht0, ht1, norm_nonneg (st₀.site x).rStored]
      linarith only [htri, ha, htr, hCin_Mr]
    · have hxT : x ∈ st₀.terminalSet := by rw [st₀.terminalSet_eq_compl_activeSet]; exact Finset.mem_compl.mpr hxA
      have hk : (st₀.site x).kind = .terminal := (Finset.mem_filter.mp hxT).2
      have hy_eq : st₀.storedDiag x = ((st₀.site x).a : ℂ) := by simp [GlobalStageState.storedDiag, hk]
      rw [hy_eq, Complex.norm_real, Real.norm_eq_abs, hleg₀.term_true x hxT, abs_mul, abs_of_pos P.hσ0]
      have hs : |Anderson3D.signVal (η x)| = 1 := by cases η x <;> simp [Anderson3D.signVal]
      rw [hs, mul_one]; linarith only [hCin_s]
  · rw [hy0_eq]
    have hxT : x ∈ st₀.terminalSet := by
      rw [st₀.terminalSet_eq_compl_activeSet, Finset.mem_compl]
      exact fun hxA => hxnotA0 (hA0_eq ▸ Finset.mem_inter.mpr ⟨hxQ, hxA⟩)
    simp [GlobalStageState.storedDiag, (Finset.mem_filter.mp hxT).2]
  · rw [hy0_eq, ht_inp]
    have hxA : x ∈ st₀.activeSet := (Finset.mem_inter.mp (hA0_eq ▸ hxA0)).2
    have hne : (st₀.site x).kind ≠ .terminal := (Finset.mem_filter.mp hxA).2
    have hdiff := abs_le.mp ((Complex.abs_im_le_norm _).trans (hleg₀.stored_prec x hxA))
    simp only [Complex.sub_im] at hdiff
    have hlo : heatEntryCD P ≤ (st₀.site x).rStored.im := by
      unfold heatEntryCD; linarith only [(hleg₀.r_bounds x hxA).1, hdiff.1, hprec_half]
    have hhi : (st₀.site x).rStored.im ≤ heatEntryCin P := by
      have h1 : (st₀.site x).rStored.im ≤ 2 * P.C_r := by
        linarith only [(hleg₀.r_bounds x hxA).2.1, hdiff.2, hprec_half, P.hcr_pos, P.hcr_le]
      have h2 : P.M_aux + 2 * P.C_r ≤ heatEntryCin P := (le_max_left _ _).trans (le_max_right _ _)
      linarith only [h1, h2, P.hMaux_pos]
    have him : -(st₀.storedDiag x).im = st₀.t * (st₀.site x).rStored.im := by
      unfold GlobalStageState.storedDiag
      cases hk : (st₀.site x).kind
      · simp [Complex.sub_im, Complex.mul_im]
      · simp [Complex.sub_im, Complex.mul_im]
      · exact absurd hk hne
    rw [him]; exact ⟨by nlinarith only [hlo, ht0], by nlinarith only [hhi, ht0]⟩
  · rw [hb_inp, ht_inp, hlam_inp]
    have hxA : x ∈ st₀.activeSet :=
      (Finset.mem_inter.mp (hA0_eq ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1)).2
    rw [H.lam_sq]; exact hleg₀.coupled_cons x hxA (hnear_coupled x hx)
  · rw [hr_inp, hy0_eq, hb_inp, ht_inp]
    have hxA : x ∈ st₀.activeSet :=
      (Finset.mem_inter.mp (hA0_eq ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1)).2
    have hdiff := abs_le.mp ((Complex.abs_im_le_norm _).trans (hleg₀.stored_prec x hxA))
    simp only [Complex.sub_im] at hdiff
    have hnorm : ‖(st₀.site x).rStored‖ ≤ 2 * P.C_r := by
      have h1 := norm_add_le ((st₀.site x).rExact) ((st₀.site x).rStored - (st₀.site x).rExact)
      rw [add_sub_cancel] at h1; linarith only [h1, (hleg₀.r_bounds x hxA).2.2, hleg₀.stored_prec x hxA, hprec_half, P.hcr_pos, P.hcr_le]
    have h2Cr : 2 * P.C_r ≤ heatEntryCin P := by
      have h := (le_max_left (P.M_aux + 2 * P.C_r) (P.σ + 1)).trans (le_max_right 12 _)
      unfold heatEntryCin; linarith only [h, P.hMaux_pos]
    have hlo : heatEntryCD P ≤ (st₀.site x).rStored.im := by
      unfold heatEntryCD; linarith only [(hleg₀.r_bounds x hxA).1, hdiff.1, hprec_half]
    have hy : st₀.storedDiag x = ((st₀.site x).a : ℂ) - (st₀.t : ℂ) * (st₀.site x).rStored := by
      unfold GlobalStageState.storedDiag; rw [hnear_coupled x hx]
    exact ⟨hnorm.trans h2Cr, hlo, hy⟩

/-- Private helper: single-energy cut-box row transfer (opaque `stE` prevents `whnf` blowup). -/
private lemma mkHeatEntry_cell_transfer_at (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool)
    (stE : GlobalStageState H.L) (hlegE : LegalStageBoundary P H η stE) (B : Finset (Torus3D H.L))
    (hB_E : B ∈ eligibleSmallComponents stE (clearingRConn stE.t))
    (ht_ok : HeatEntryClockOK P stE.t)
    (hL_met : 4 * (Nat.ceil (2 * (P.C_met * stE.t ^ (-(103 / 100 : ℝ)))) + 2) + 2 < H.L)
    (inp : HeatBoxInput H.L) (E : ℝ)
    (hQ_E : inp.Q = clearingCutBox H.L stE.terminalSet B (clearingRInner stE.t))
    (hA0_E : inp.A0 = inp.Q ∩ stE.activeSet) (hB_eq : inp.B = B)
    (hy0_E : inp.y0 = stE.storedDiag) (ht_E : inp.t = stE.t) (hEE : stE.E = E)
    (i : Torus3D H.L) (hi : i ∈ heatNearSet inp) :
    Traces.vecNorm (fun j : {u // u ∈ stE.activeSet} =>
      (if hi' : i ∈ inp.Q then if hj' : j.1 ∈ inp.Q then
          (cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hi'⟩ ⟨j.1, hj'⟩ else 0 else 0) -
        stE.fullRes i j.1) ≤ inp.t ^ (4950 : ℕ) := by
  rcases ht_ok with ⟨_, hprec_half, hct12, hmet_le, _, _, _, _, hrow_tail, hblk_sm, _, _⟩
  set Q_E := clearingCutBox H.L stE.terminalSet B (clearingRInner stE.t)
  have hQ_card_E : (Q_E.card : ℝ) ≤ stE.t ^ (-30 : ℝ) := by rw [← hQ_E, ← ht_E]; exact inp.hQ_card
  have htr := (clearingCutBox_entry_row_diff_le P H η stE hlegE B hB_E
    hL_met hprec_half hct12 hmet_le hrow_tail hQ_card_E hblk_sm).1
  have hi' : i ∈ ((Q_E ∩ stE.activeSet).filter
      (fun w => ∃ b ∈ B, (torusL1Dist H.L w b : ℝ) ≤ 2 * stE.t ^ (-4 : ℝ))) := by
    unfold heatNearSet at hi; rwa [hA0_E, hQ_E, hB_eq, ht_E] at hi
  have h1 : Traces.vecNorm (fun j : {u // u ∈ stE.activeSet} =>
      (if hi' : i ∈ Q_E then if hj' : j.1 ∈ Q_E then
          (cutSchrodingerMat H.L Q_E stE.storedDiag stE.E)⁻¹ ⟨i, hi'⟩ ⟨j.1, hj'⟩ else 0 else 0) -
        stE.fullRes i j.1) ≤ stE.t ^ (4950 : ℕ) := htr i hi'
  have hfn_eq : (fun j : {u // u ∈ stE.activeSet} =>
      (if hi' : i ∈ inp.Q then if hj' : j.1 ∈ inp.Q then
          (cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hi'⟩ ⟨j.1, hj'⟩ else 0 else 0) - stE.fullRes i j.1) =
      (fun j : {u // u ∈ stE.activeSet} =>
        (if hi' : i ∈ Q_E then if hj' : j.1 ∈ Q_E then
            (cutSchrodingerMat H.L Q_E stE.storedDiag stE.E)⁻¹ ⟨i, hi'⟩ ⟨j.1, hj'⟩ else 0 else 0) - stE.fullRes i j.1) :=
    funext fun j => congrArg (· - stE.fullRes i j.1)
      (cutSchrodingerMat_inv_congr hQ_E hy0_E hEE.symm i j.1)
  rw [ht_E]; exact le_of_eq_of_le (congrArg Traces.vecNorm hfn_eq) h1

/-- Private helper: open-cell energy transfer `htrans` and pointwise entry bound `hpt_tr`. -/
private lemma mkHeatEntry_cell_transfer (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool)
    (st : ℝ → GlobalStageState H.L) (E_lo E_hi : ℝ) (hE_lt : E_lo < E_hi)
    (s : ℕ) (hstage : ∀ E ∈ Set.Ioo E_lo E_hi, (st E).stage = s + 1 ∧ (st E).E = E)
    (hsite_const : ∀ E₁ ∈ Set.Ioo E_lo E_hi, ∀ E₂ ∈ Set.Ioo E_lo E_hi, (st E₁).site = (st E₂).site)
    (hleg_all : ∀ E ∈ Set.Ioo E_lo E_hi, LegalStageBoundary P H η (st E))
    (B : Finset (Torus3D H.L)) (st₀ : GlobalStageState H.L) (hst₀ : st₀ = st ((E_lo + E_hi) / 2))
    (hB_mem : B ∈ eligibleSmallComponents st₀ (clearingRConn st₀.t))
    (ht_ok : HeatEntryClockOK P st₀.t)
    (hL_met : 4 * (Nat.ceil (2 * (P.C_met * st₀.t ^ (-(103 / 100 : ℝ)))) + 2) + 2 < H.L)
    (inp : HeatBoxInput H.L)
    (hQ_eq : inp.Q = clearingCutBox H.L st₀.terminalSet B (clearingRInner st₀.t))
    (hA0_eq : inp.A0 = inp.Q ∩ st₀.activeSet)
    (hB_eq : inp.B = B) (hy0_eq : inp.y0 = st₀.storedDiag) (ht_inp : inp.t = st₀.t) :
    (∀ E ∈ Set.Ioo E_lo E_hi, (st E).t = st₀.t ∧ (st E).site = st₀.site ∧
      (st E).activeSet = st₀.activeSet ∧ (st E).terminalSet = st₀.terminalSet ∧
      (st E).storedDiag = st₀.storedDiag ∧ (st E).E = E) ∧
    (∀ E ∈ Set.Ioo E_lo E_hi, ∀ i ∈ heatNearSet inp,
      Traces.vecNorm (fun j : {u // u ∈ (st E).activeSet} =>
        (if hi : i ∈ inp.Q then if hj : j.1 ∈ inp.Q then
            (cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hi⟩ ⟨j.1, hj⟩ else 0 else 0) -
          (st E).fullRes i j.1) ≤ inp.t ^ (4950 : ℕ)) := by
  let E_mid : ℝ := (E_lo + E_hi) / 2
  have hEmid : E_mid ∈ Set.Ioo E_lo E_hi := ⟨by dsimp only [E_mid]; linarith, by dsimp only [E_mid]; linarith⟩
  have hleg₀ : LegalStageBoundary P H η st₀ := hst₀ ▸ hleg_all E_mid hEmid
  have hst₀_stage : st₀.stage = s + 1 := hst₀ ▸ (hstage E_mid hEmid).1
  have hsame : ∀ E ∈ Set.Ioo E_lo E_hi,
      (st E).t = st₀.t ∧ (st E).site = st₀.site ∧ (st E).activeSet = st₀.activeSet ∧
      (st E).terminalSet = st₀.terminalSet ∧ (st E).storedDiag = st₀.storedDiag ∧ (st E).E = E := fun E hE => by
    have hsite : (st E).site = st₀.site := by rw [hst₀]; exact hsite_const E hE E_mid hEmid
    have hstE := hstage E hE
    have htE : (st E).t = st₀.t := by rw [(hleg_all E hE).t_eq, hstE.1, ← hst₀_stage, ← hleg₀.t_eq]
    refine ⟨htE, hsite, ?_, ?_, ?_, hstE.2⟩
    · ext x; simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and, hsite]
    · ext x; simp only [GlobalStageState.terminalSet, Finset.mem_filter, Finset.mem_univ, true_and, hsite]
    · funext x; simp only [GlobalStageState.storedDiag, hsite, htE]
  refine ⟨hsame, fun E hE i hi => ?_⟩
  obtain ⟨htE, hsiteE, hactE, htermE, hsdE, hEE⟩ := hsame E hE
  have hB_E : B ∈ eligibleSmallComponents (st E) (clearingRConn (st E).t) := by
    have hpE : (st E).pendingSet = st₀.pendingSet := by
      ext x; simp only [GlobalStageState.pendingSet, Finset.mem_filter, Finset.mem_univ, true_and, hsiteE]
    simp only [eligibleSmallComponents, hpE, htE]; exact hB_mem
  exact mkHeatEntry_cell_transfer_at P H η (st E) (hleg_all E hE) B hB_E (by rwa [htE]) (by rwa [htE]) inp E
    (by rw [hQ_eq, htermE, htE]) (by rw [hA0_eq, hactE]) hB_eq (hy0_eq.trans hsdE.symm) (ht_inp.trans htE.symm) hEE i hi

/-- Private helper assembling `HeatEntryData H.L` cleanly from factored lemmas. -/
private def mkHeatEntryDataAux (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool)
    (st : ℝ → GlobalStageState H.L) (E_lo E_hi : ℝ) (hE_lt : E_lo < E_hi)
    (hE_sub : Set.Ioo E_lo E_hi ⊆ Set.Ioo P.u P.v)
    (s : ℕ) (hclear : s + 1 ≤ H.J_clear)
    (hstage : ∀ E ∈ Set.Ioo E_lo E_hi, (st E).stage = s + 1 ∧ (st E).E = E)
    (hsite_const : ∀ E₁ ∈ Set.Ioo E_lo E_hi, ∀ E₂ ∈ Set.Ioo E_lo E_hi, (st E₁).site = (st E₂).site)
    (hleg_all : ∀ E ∈ Set.Ioo E_lo E_hi, LegalStageBoundary P H η (st E))
    (hnonpend_coupled : ∀ E ∈ Set.Ioo E_lo E_hi, ∀ x ∈ (st E).activeSet,
      x ∉ (st E).pendingSet → ((st E).site x).kind = .coupled)
    (B : Finset (Torus3D H.L)) (st₀ : GlobalStageState H.L) (hst₀ : st₀ = st ((E_lo + E_hi) / 2))
    (hB_mem : B ∈ eligibleSmallComponents st₀ (clearingRConn st₀.t))
    (ht_ok : HeatEntryClockOK P st₀.t)
    (inp : HeatBoxInput H.L)
    (hQ_eq : inp.Q = clearingCutBox H.L st₀.terminalSet B (clearingRInner st₀.t))
    (hA0_eq : inp.A0 = inp.Q ∩ st₀.activeSet) (hB_eq : inp.B = B)
    (hy0_eq : inp.y0 = st₀.storedDiag) (ht_inp : inp.t = st₀.t) (hlam_inp : inp.lam = H.lam)
    (hb_inp : inp.b_ext = fun x => (st₀.site x).a) (hr_inp : inp.r_ext = fun x => (st₀.site x).rStored)
    (hAb_inp : inp.A_bound = heatEntryABound P) : HeatEntryData H.L :=
  have hEmid : (E_lo + E_hi) / 2 ∈ Set.Ioo E_lo E_hi := ⟨by linarith, by linarith⟩
  have hleg₀ : LegalStageBoundary P H η st₀ := hst₀ ▸ hleg_all _ hEmid
  have hst₀_stage : st₀.stage = s + 1 := hst₀ ▸ (hstage _ hEmid).1
  have ht1 : st₀.t ≤ 1 := hleg₀.t_eq ▸ H.clock_le_one st₀.stage
  have hgeom := mkHeatEntry_geom P H η s hclear B st₀ hleg₀ hst₀_stage hB_mem ht_ok inp hQ_eq hA0_eq hB_eq ht_inp
  have hnear_coupled : ∀ x ∈ heatNearSet inp \ inp.B, (st₀.site x).kind = .coupled := fun x hx => by
    have hxB : x ∉ B := hB_eq ▸ (Finset.mem_sdiff.mp hx).2
    have hxA0 := hA0_eq ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
    have hpad := clearingCutBox_pad_radius st₀.terminalSet B (clearingRInner st₀.t) (fun u v => hleg₀.collapsed_metric u v)
    have hx_not_pend : x ∉ st₀.pendingSet := fun hxP =>
      hxB (clearingCutBox_no_other_pending st₀.pendingSet st₀.terminalSet (clearingRConn st₀.t)
        (clearingRInner st₀.t) (clearingRPad P st₀.t) (Finset.mem_filter.mp hB_mem).1 hpad
        ht_ok.2.2.2.2.2.1 x (hQ_eq ▸ (Finset.mem_inter.mp hxA0).1) hxP)
    exact hst₀.symm ▸ hnonpend_coupled _ hEmid x (hst₀ ▸ (Finset.mem_inter.mp hxA0).2) (hst₀ ▸ hx_not_pend)
  have hdiag := mkHeatEntry_diag P H η st₀ hleg₀ ht_ok.2.1 inp hA0_eq hy0_eq ht_inp hlam_inp hb_inp hr_inp hnear_coupled
  have htr := mkHeatEntry_cell_transfer P H η st E_lo E_hi hE_lt s hstage hsite_const hleg_all B st₀ hst₀
    hB_mem ht_ok hgeom.2.2.1 inp hQ_eq hA0_eq hB_eq hy0_eq ht_inp
  have hpt_tr : ∀ E ∈ Set.Ioo E_lo E_hi, ∀ i (hi : i ∈ heatNearSet inp), ∀ j ∈ (st E).activeSet,
      (hjQ : j ∈ inp.Q) →
      ‖(cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, inp.hA0_sub_Q (Finset.mem_filter.mp hi).1⟩ ⟨j, hjQ⟩ -
        (st E).fullRes i j‖ ≤ inp.t ^ (4950 : ℕ) := fun E hE i hi j hjA hjQ => by
    have hhiQ : i ∈ inp.Q := inp.hA0_sub_Q (Finset.mem_filter.mp hi).1
    refine le_trans (Real.le_sqrt_of_sq_le ?_) (htr.2 E hE i hi)
    unfold Traces.vecNormSq
    have hterm := Finset.single_le_sum (f := fun u : {u // u ∈ (st E).activeSet} =>
      ‖(if hi' : i ∈ inp.Q then if hj' : u.1 ∈ inp.Q then
          (cutSchrodingerMat H.L inp.Q inp.y0 E)⁻¹ ⟨i, hi'⟩ ⟨u.1, hj'⟩ else 0 else 0) -
        (st E).fullRes i u.1‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨j, hjA⟩ : {u // u ∈ (st E).activeSet}))
    simpa only [dite_eq_left hhiQ, dite_eq_left hjQ] using hterm
  { inp := inp
    E_lo := E_lo
    E_hi := E_hi
    c_D := heatEntryCD P
    C_in := heatEntryCin P
    C_met := P.C_met
    y_core_fin := fun b => P.σ * Anderson3D.signVal (η b)
    hL3 := by have := H.hL_ge8; omega
    hE_lt := hE_lt
    hE_bd := by
      have hlo : -6 ≤ E_lo := by
        by_contra hlt; push Not at hlt
        set δ := min ((-6 - E_lo) / 2) ((E_hi - E_lo) / 2)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
        have hmem : E_lo + δ ∈ Set.Ioo E_lo E_hi :=
          ⟨by linarith, by linarith [min_le_right ((-6 - E_lo) / 2) ((E_hi - E_lo) / 2)]⟩
        have h1 := P.hu_gt.trans (hE_sub hmem).1
        linarith [min_le_left ((-6 - E_lo) / 2) ((E_hi - E_lo) / 2)]
      have hhi : E_hi ≤ 6 := by
        by_contra hgt; push Not at hgt
        set δ := min ((E_hi - 6) / 2) ((E_hi - E_lo) / 2)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
        have hmem : E_hi - δ ∈ Set.Ioo E_lo E_hi :=
          ⟨by linarith [min_le_right ((E_hi - 6) / 2) ((E_hi - E_lo) / 2)], by linarith⟩
        have h1 := (hE_sub hmem).2.trans P.hv_lt
        linarith [min_le_left ((E_hi - 6) / 2) ((E_hi - E_lo) / 2)]
      have h12 : (12 : ℝ) ≤ heatEntryCin P := le_max_left _ _
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    hcD_pos := heatEntryCD_pos P
    hCD_le := heatEntryCD_le_Cin P
    hCin_ge1 := one_le_heatEntryCin P
    hCmet_nn := P.hCmet_pos.le
    hlam_pos := hlam_inp ▸ Real.sqrt_pos.mpr (Replay.lambdaSq_pos P.hσ0 P.hq0 P.hq_lt1 H.hm_pos)
    hL_large := hgeom.2.1
    hQ_diam := hgeom.1
    hB_nbhd := hgeom.2.2.2.1
    hno_cut_term := hgeom.2.2.2.2.1
    hmetric0 := hgeom.2.2.2.2.2
    hy0_bd := hdiag.1
    hcore_bd := fun b _ => by
      have h1 : |P.σ * Anderson3D.signVal (η b)| = P.σ := by
        rw [abs_mul, abs_of_pos P.hσ0]; cases η b <;> simp [Anderson3D.signVal]
      have h2 : P.σ + 1 ≤ heatEntryCin P := (le_max_right _ _).trans (le_max_right _ _)
      rw [h1]; linarith only [h2]
    hreal_T0 := hdiag.2.1
    hdamp_A0 := hdiag.2.2.1
    hb_ext := hdiag.2.2.2.1
    hr_ext := hdiag.2.2.2.2
    hG0_spatial := fun E hE i hi j hj => by
      obtain ⟨htE, _, hactE, _, _, _⟩ := htr.1 E hE
      have hjA : j ∈ (st E).activeSet := hactE.symm ▸ (Finset.mem_inter.mp (hA0_eq ▸ (Finset.mem_filter.mp hj).1)).2
      rw [hAb_inp]
      exact mkHeatEntry_G0_spatial P H η inp (st E) (hleg_all E hE) E (ht_inp.trans htE.symm)
        (fun x hx => hactE.symm ▸ (Finset.mem_inter.mp (hA0_eq ▸ hx)).2) hgeom.1 (ht_inp ▸ ht_ok.2.2.2.2.2.2.2.2.2.2.1) hi hj
        (hpt_tr E hE i hi j hjA (inp.hA0_sub_Q (Finset.mem_filter.mp hj).1))
    hG0_row4 := fun E hE i hi => by
      obtain ⟨htE, _, hactE, _, _, _⟩ := htr.1 E hE
      rw [hAb_inp]
      exact mkHeatEntry_G0_row4 P H η inp (st E) (hleg_all E hE) E (ht_inp.trans htE.symm) (ht_inp ▸ ht1)
        (fun x hx => hactE.symm ▸ (Finset.mem_inter.mp (hA0_eq ▸ hx)).2) hi (htr.2 E hE i hi)
    hG0_defect := fun E hE x hx => by
      obtain ⟨htE, hsiteE, hactE, _, _, _⟩ := htr.1 E hE
      have hxK := (Finset.mem_sdiff.mp hx).1
      have hxA : x ∈ (st E).activeSet := hactE.symm ▸ (Finset.mem_inter.mp (hA0_eq ▸ (Finset.mem_filter.mp hxK).1)).2
      exact mkHeatEntry_G0_defect P H η inp (st E) (hleg_all E hE) E (ht_inp.trans htE.symm)
        (ht_inp ▸ ht1) (ht_inp ▸ ht_ok.2.1) (ht_inp ▸ ht_ok.2.2.2.2.2.2.2.2.2.2.2)
        hx hxA (by rw [hsiteE]; exact hnear_coupled x hx)
        (by rw [hb_inp, hsiteE]) (by rw [hr_inp, hsiteE])
        (hpt_tr E hE x hxK x hxA (inp.hA0_sub_Q (Finset.mem_filter.mp hxK).1)) }

/-- **Concrete `AdaptiveHeat.HeatEntryData H.L` Constructor**:
Constructs a complete `HeatEntryData H.L` whose `.inp` is `StageTrans.mkHeatBoxInput`,
from any legal post-1st-reset state family `st : ℝ → GlobalStageState H.L` over an open entering
cell `(E_lo, E_hi) ⊆ (P.u, P.v)` on which site records are constant and every non-pending active
site is `.coupled`. -/
def mkHeatEntryData (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool)
    (st : ℝ → GlobalStageState H.L) (E_lo E_hi : ℝ) (hE_lt : E_lo < E_hi)
    (hE_sub : Set.Ioo E_lo E_hi ⊆ Set.Ioo P.u P.v)
    (s : ℕ) (hclear : s + 1 ≤ H.J_clear)
    (hstage : ∀ E ∈ Set.Ioo E_lo E_hi, (st E).stage = s + 1 ∧ (st E).E = E)
    (hsite_const : ∀ E₁ ∈ Set.Ioo E_lo E_hi, ∀ E₂ ∈ Set.Ioo E_lo E_hi, (st E₁).site = (st E₂).site)
    (hleg_all : ∀ E ∈ Set.Ioo E_lo E_hi, LegalStageBoundary P H η (st E))
    (hnonpend_coupled : ∀ E ∈ Set.Ioo E_lo E_hi, ∀ x ∈ (st E).activeSet,
      x ∉ (st E).pendingSet → ((st E).site x).kind = .coupled)
    (B0 : ℕ) (B : Finset (Torus3D H.L))
    (hB_mem : B ∈ eligibleSmallComponents (st ((E_lo + E_hi) / 2)) (clearingRConn (H.clock (s + 1))))
    (ht_ok : HeatEntryClockOK P (H.clock (s + 1))) :
    HeatEntryData H.L := by
  let E_mid : ℝ := (E_lo + E_hi) / 2
  have hEmid : E_mid ∈ Set.Ioo E_lo E_hi := ⟨by dsimp only [E_mid]; linarith, by dsimp only [E_mid]; linarith⟩
  let st₀ := st E_mid
  have hleg₀ : LegalStageBoundary P H η st₀ := hleg_all E_mid hEmid
  have hst₀_stage : st₀.stage = s + 1 := (hstage E_mid hEmid).1
  have ht_eq₀ : st₀.t = H.clock (s + 1) := by rw [hleg₀.t_eq, hst₀_stage]
  have hB_mem' : B ∈ eligibleSmallComponents st₀ (clearingRConn st₀.t) := by rwa [ht_eq₀]
  have ht_ok' : HeatEntryClockOK P st₀.t := by rwa [ht_eq₀]
  have hpad : ∀ x ∈ clearingCutBox H.L st₀.terminalSet B (clearingRInner st₀.t),
      ∃ b ∈ B, torusL1Dist H.L x b ≤ clearingRPad P st₀.t :=
    clearingCutBox_pad_radius st₀.terminalSet B (clearingRInner st₀.t) (fun x y => hleg₀.collapsed_metric x y)
  have hQ_card_le : ((B.card * (2 * clearingRPad P st₀.t + 1) ^ 3 : ℕ) : ℝ) ≤ st₀.t ^ (-30 : ℝ) := by
    have hB_le : (B.card : ℝ) ≤ st₀.t ^ (-Freedman.nuPar) := (Finset.mem_filter.mp hB_mem').2
    push_cast
    exact (mul_le_mul_of_nonneg_right hB_le (by positivity)).trans ht_ok'.2.2.2.2.2.2.1
  let inp : HeatBoxInput H.L := mkHeatBoxInput P H η st₀ hleg₀ (hst₀_stage ▸ hclear)
    (heatEntryABound P) (one_le_heatEntryABound P) B0 (clearingRConn st₀.t)
    (clearingRInner st₀.t) (clearingRPad P st₀.t) B hB_mem' hpad hQ_card_le
  exact mkHeatEntryDataAux P H η st E_lo E_hi hE_lt hE_sub s hclear hstage hsite_const hleg_all
    hnonpend_coupled B st₀ rfl hB_mem' ht_ok' inp rfl rfl rfl rfl rfl rfl rfl rfl rfl

end HeatEntryConstruction

/-!
================================================================================
## Section 2: Concrete Adaptive Heat Process, All 28 Branch Hypotheses &
`TotalNumFail` Cover
================================================================================
-/

section ConcreteHeatProcess

/-! ### 2A. A Priori Cut-Box Resolvent , Dyadic Initial Cells & Pole Avoidance -/

/-- Explicit small-clock predicate for the a priori bound, dyadic initial cells,
pole-avoidance subdivision, and Woodbury transfer. -/
def HeatAprioriClockOK (c_D C_in C_met t : ℝ) : Prop :=
  t ≤ 1 / 4 ∧
  c_D * t ≤ 1 ∧
  10 * (C_met + 4) * t ^ (-(103 / 100 : ℝ)) + 20 ≤ t ^ (-10 : ℝ) ∧
  (2 * C_in + 6) ≤ Real.exp (t ^ (-(1 / 100 : ℝ))) ∧
  4 * (C_met + 5) * t ^ (-(104 / 100 : ℝ)) + 4 * Real.log (2 / (c_D * t)) + 30 * Replay.logClock t + 16 ≤
    t ^ (-(106 / 100 : ℝ)) ∧
  (2 * C_in + 2) * t ^ (-6000 : ℝ) + (4 * t ^ (-(106 / 100 : ℝ)) + 5) * t ^ (-30 : ℝ) * (6 * t ^ (-6000 : ℝ)) ≤
    C_in * t ^ (-6040 : ℝ) + 1 ∧
  4 * t ^ (70 : ℕ) ≤ 1 ∧
  4 * (c_D * t)⁻¹ * t ^ (170 : ℕ) ≤ 1 ∧
  2 * t ^ (20 : ℕ) ≤ 1 ∧
  (8 * C_in ^ 2 + 4) * max 1 ((c_D * t)⁻¹ ^ 2) * t ^ (200 : ℕ) ≤ 1 / 4

/-- Existence of a uniform positive threshold `t_ap > 0` satisfying `HeatAprioriClockOK`. -/
lemma exists_heatApriori_thresh {c_D C_in C_met : ℝ}
    (hcD : 0 < c_D) (hCin : 1 ≤ C_in) (hCmet : 0 ≤ C_met) :
    ∃ t_ap : ℝ, 0 < t_ap ∧ t_ap ≤ 1 / 4 ∧
      ∀ t : ℝ, 0 < t → t ≤ t_ap → HeatAprioriClockOK c_D C_in C_met t := by
  have h1 : ∃ t1 > 0, ∀ t, 0 < t → t ≤ t1 → 10 * (C_met + 4) * t ^ (-(103 / 100 : ℝ)) + 20 ≤ t ^ (-10 : ℝ) := by
    let K : ℝ := 10 * (C_met + 4) + 20
    have hK_pos : 0 < K := by dsimp only [K]; linarith
    refine ⟨min (1 / 2) (1 / K), lt_min (by norm_num) (div_pos zero_lt_one hK_pos), fun t ht0 ht_le => ?_⟩
    have ht1 : t ≤ 1 := ht_le.trans ((min_le_left _ _).trans (by norm_num))
    have hK : K * t ≤ 1 := by have := (le_div_iff₀ hK_pos).mp (ht_le.trans (min_le_right _ _)); linarith
    have h2 : t ^ (-(103 / 100 : ℝ)) ≤ t ^ (-9 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)
    have h1g : (1 : ℝ) ≤ t ^ (-9 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
    have hrel : t ^ (-9 : ℝ) = t * t ^ (-10 : ℝ) := by
      calc t ^ (-9 : ℝ) = t ^ ((1 : ℝ) + (-10 : ℝ)) := by norm_num
        _ = t ^ (1 : ℝ) * t ^ (-10 : ℝ) := Real.rpow_add ht0 _ _
        _ = t * t ^ (-10 : ℝ) := by rw [Real.rpow_one]
    have h3 : 10 * (C_met + 4) * t ^ (-(103 / 100 : ℝ)) + 20 ≤ K * t ^ (-9 : ℝ) := by dsimp only [K]; nlinarith
    have h4 : K * t ^ (-9 : ℝ) = (K * t) * t ^ (-10 : ℝ) := by rw [hrel]; ring
    rw [h4] at h3; exact h3.trans (by simpa using mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg ht0.le (-10 : ℝ)))
  obtain ⟨t1, ht1_pos, ht1_bd⟩ := h1
  let t2 : ℝ := min (1 / 2) ((1 / (Real.log (2 * C_in + 6) + 1)) ^ (100 : ℕ))
  have ht2_pos : 0 < t2 := lt_min (by norm_num) (pow_pos (div_pos zero_lt_one (by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * C_in + 6 by linarith); linarith)) 100)
  obtain ⟨t3, ht3_pos, _, ht3_bd⟩ := Multiscale.linear_log_le_rpow_neg (C := 34) (α := 1 / 100) (by norm_num) (by norm_num)
  let K4 : ℝ := 4 * (C_met + 5) + 34 + 4 * |Real.log (2 / c_D)| + 16
  have hK4_pos : 0 < K4 := by dsimp only [K4]; have := abs_nonneg (Real.log (2 / c_D)); linarith
  let t4 : ℝ := min (1 / 4) ((1 / K4) ^ (50 : ℕ))
  have ht4_pos : 0 < t4 := lt_min (by norm_num) (pow_pos (div_pos zero_lt_one hK4_pos) 50)
  let K5 : ℝ := 2 * C_in + 60
  have hK5_pos : 0 < K5 := by dsimp only [K5]; linarith
  let t5 : ℝ := min (1 / 4) (1 / K5)
  have ht5_pos : 0 < t5 := lt_min (by norm_num) (div_pos zero_lt_one hK5_pos)
  let K6 : ℝ := (8 * C_in ^ 2 + 4) * (1 + c_D⁻¹ ^ 2) * 4 + 4 / c_D + c_D + 4
  have hK6_pos : 0 < K6 := by dsimp only [K6]; positivity
  let t6 : ℝ := min (1 / 4) (1 / K6)
  have ht6_pos : 0 < t6 := lt_min (by norm_num) (div_pos zero_lt_one hK6_pos)
  let t_ap : ℝ := min t1 (min t2 (min t3 (min t4 (min t5 t6))))
  refine ⟨t_ap, lt_min ht1_pos (lt_min ht2_pos (lt_min ht3_pos (lt_min ht4_pos (lt_min ht5_pos ht6_pos)))),
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))),
    fun t ht0 ht_le => ?_⟩
  have hlt1 : t ≤ t1 := ht_le.trans (min_le_left _ _)
  have hlt2 : t ≤ t2 := ht_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlt3 : t ≤ t3 := ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hlt4 : t ≤ t4 := ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hlt5 : t ≤ t5 := ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hlt6 : t ≤ t6 := ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have htq : t ≤ 1 / 4 := hlt4.trans (min_le_left _ _)
  have ht1 : t ≤ 1 := htq.trans (by norm_num)
  have hK6 : K6 * t ≤ 1 := by have := (le_div_iff₀ hK6_pos).mp (hlt6.trans (min_le_right _ _)); linarith
  have hcDt : c_D * t ≤ 1 := by
    have hsub : c_D ≤ K6 := by
      have hnn : 0 ≤ (8 * C_in ^ 2 + 4) * (1 + c_D⁻¹ ^ 2) * 4 + 4 / c_D + 4 := by positivity
      dsimp only [K6]; linarith
    exact (mul_le_mul_of_nonneg_right hsub ht0.le).trans hK6
  have h2C : 2 * C_in + 6 ≤ Real.exp (t ^ (-(1 / 100 : ℝ))) := by
    have hlog_nn : 0 ≤ Real.log (2 * C_in + 6) := Real.log_nonneg (by linarith)
    have hp : t ≤ (1 / (Real.log (2 * C_in + 6) + 1)) ^ (100 : ℕ) := hlt2.trans (min_le_right _ _)
    have hr := Real.rpow_le_rpow ht0.le hp (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((100 : ℕ) : ℝ) * (1 / 100 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
    have hinv : Real.log (2 * C_in + 6) + 1 ≤ t ^ (-(1 / 100 : ℝ)) := by
      rw [Real.rpow_neg ht0.le, le_inv_comm₀ (by linarith) (Real.rpow_pos_of_pos ht0 _)]; simpa [one_div] using hr
    rw [← Real.exp_log (by linarith : 0 < 2 * C_in + 6)]; exact Real.exp_le_exp.mpr (by linarith)
  have h4 : 4 * (C_met + 5) * t ^ (-(104 / 100 : ℝ)) + 4 * Real.log (2 / (c_D * t)) + 30 * Replay.logClock t + 16 ≤ t ^ (-(106 / 100 : ℝ)) := by
    have hlog_split : Real.log (2 / (c_D * t)) = Real.log (2 / c_D) + Replay.logClock t := by
      unfold Replay.logClock; rw [← Real.log_mul (div_pos two_pos hcD).ne' (one_div_pos.mpr ht0).ne']; congr 1; field_simp [hcD.ne', ht0.ne']
    have hlin : 34 * (1 + Replay.logClock t) ≤ t ^ (-(1 / 100 : ℝ)) := ht3_bd t ht0 hlt3
    have h1_le : (1 : ℝ) ≤ t ^ (-(104 / 100 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
    have h01_le : t ^ (-(1 / 100 : ℝ)) ≤ t ^ (-(104 / 100 : ℝ)) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)
    have hsum : 4 * (C_met + 5) * t ^ (-(104 / 100 : ℝ)) + 4 * Real.log (2 / (c_D * t)) + 30 * Replay.logClock t + 16 ≤ K4 * t ^ (-(104 / 100 : ℝ)) := by
      rw [hlog_split]; dsimp only [K4]
      have hlog_bd : 4 * Real.log (2 / c_D) ≤ 4 * |Real.log (2 / c_D)| * t ^ (-(104 / 100 : ℝ)) := by
        have h1' : Real.log (2 / c_D) ≤ |Real.log (2 / c_D)| := le_abs_self _
        have h2' : |Real.log (2 / c_D)| ≤ |Real.log (2 / c_D)| * t ^ (-(104 / 100 : ℝ)) := le_mul_of_one_le_right (abs_nonneg _) h1_le
        linarith
      have h34_bd : 34 * Replay.logClock t ≤ 34 * t ^ (-(104 / 100 : ℝ)) := by linarith
      linarith
    have hK4t : K4 * t ^ (2 / 100 : ℝ) ≤ 1 := by
      have hp := Real.rpow_le_rpow ht0.le (hlt4.trans (min_le_right _ _)) (by norm_num : (0 : ℝ) ≤ 2 / 100)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((50 : ℕ) : ℝ) * (2 / 100 : ℝ) = 1 by norm_num, Real.rpow_one, one_div] at hp
      have hm := mul_le_mul_of_nonneg_left hp hK4_pos.le; rwa [mul_inv_cancel₀ hK4_pos.ne'] at hm
    have hrel : K4 * t ^ (-(104 / 100 : ℝ)) = (K4 * t ^ (2 / 100 : ℝ)) * t ^ (-(106 / 100 : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add ht0]; congr 2; norm_num
    rw [hrel] at hsum; exact hsum.trans (by simpa using mul_le_mul_of_nonneg_right hK4t (Real.rpow_nonneg ht0.le (-(106 / 100 : ℝ))))
  have h5 : (2 * C_in + 2) * t ^ (-6000 : ℝ) + (4 * t ^ (-(106 / 100 : ℝ)) + 5) * t ^ (-30 : ℝ) * (6 * t ^ (-6000 : ℝ)) ≤ C_in * t ^ (-6040 : ℝ) + 1 := by
    have hK5 : K5 * t ≤ 1 := by have := (le_div_iff₀ hK5_pos).mp (hlt5.trans (min_le_right _ _)); linarith
    have h1a : t ^ (-6000 : ℝ) ≤ t ^ (-6039 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)
    have h1b : (1 : ℝ) ≤ t ^ (-(106 / 100 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
    have h1c : t ^ (-(106 / 100 : ℝ)) * t ^ (-30 : ℝ) * t ^ (-6000 : ℝ) ≤ t ^ (-6039 : ℝ) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)
    have htot : (2 * C_in + 2) * t ^ (-6000 : ℝ) + (4 * t ^ (-(106 / 100 : ℝ)) + 5) * t ^ (-30 : ℝ) * (6 * t ^ (-6000 : ℝ)) ≤ K5 * t ^ (-6039 : ℝ) := by
      have hfac1 : 4 * t ^ (-(106 / 100 : ℝ)) + 5 ≤ 9 * t ^ (-(106 / 100 : ℝ)) := by linarith
      have hfac : (4 * t ^ (-(106 / 100 : ℝ)) + 5) * t ^ (-30 : ℝ) * (6 * t ^ (-6000 : ℝ)) ≤ 54 * (t ^ (-(106 / 100 : ℝ)) * t ^ (-30 : ℝ) * t ^ (-6000 : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac1 (Real.rpow_nonneg ht0.le (-30 : ℝ))) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (Real.rpow_nonneg ht0.le (-6000 : ℝ)))
        linarith
      have hterm1 : (2 * C_in + 2) * t ^ (-6000 : ℝ) ≤ (2 * C_in + 2) * t ^ (-6039 : ℝ) :=
        mul_le_mul_of_nonneg_left h1a (by linarith)
      have hterm2 : 54 * (t ^ (-(106 / 100 : ℝ)) * t ^ (-30 : ℝ) * t ^ (-6000 : ℝ)) ≤ 54 * t ^ (-6039 : ℝ) :=
        mul_le_mul_of_nonneg_left h1c (by norm_num)
      dsimp only [K5]; linarith [Real.rpow_pos_of_pos ht0 (-6039 : ℝ)]
    have hrel : K5 * t ^ (-6039 : ℝ) = (K5 * t) * t ^ (-6040 : ℝ) := by
      calc K5 * t ^ (-6039 : ℝ) = K5 * t ^ ((1 : ℝ) + (-6040 : ℝ)) := by norm_num
        _ = K5 * (t ^ (1 : ℝ) * t ^ (-6040 : ℝ)) := by rw [Real.rpow_add ht0]
        _ = (K5 * t) * t ^ (-6040 : ℝ) := by rw [Real.rpow_one]; ring
    rw [hrel] at htot
    have h6 := htot.trans (by simpa using mul_le_mul_of_nonneg_right hK5 (Real.rpow_nonneg ht0.le (-6040 : ℝ)))
    nlinarith [hCin, Real.rpow_pos_of_pos ht0 (-6040 : ℝ)]
  have hpow_le : ∀ n : ℕ, 1 ≤ n → t ^ n ≤ t := fun n hn => by simpa using pow_le_pow_of_le_one ht0.le ht1 hn
  have h70 : 4 * t ^ (70 : ℕ) ≤ 1 := by have := hpow_le 70 (by omega); linarith
  have h20 : 2 * t ^ (20 : ℕ) ≤ 1 := by have := hpow_le 20 (by omega); linarith
  have h170 : 4 * (c_D * t)⁻¹ * t ^ (170 : ℕ) ≤ 1 := by
    have heq : 4 * (c_D * t)⁻¹ * t ^ (170 : ℕ) = (4 / c_D) * t ^ (169 : ℕ) := by
      rw [show (170 : ℕ) = 169 + 1 by norm_num, pow_succ]; field_simp [hcD.ne', ht0.ne']
    rw [heq]; have hle : (4 / c_D) * t ^ (169 : ℕ) ≤ (4 / c_D) * t := mul_le_mul_of_nonneg_left (hpow_le 169 (by omega)) (by positivity)
    have hsub : 4 / c_D ≤ K6 := by
      have hnn : 0 ≤ (8 * C_in ^ 2 + 4) * (1 + c_D⁻¹ ^ 2) * 4 + c_D + 4 := by positivity
      dsimp only [K6]; linarith
    exact hle.trans ((mul_le_mul_of_nonneg_right hsub ht0.le).trans hK6)
  have h200 : (8 * C_in ^ 2 + 4) * max 1 ((c_D * t)⁻¹ ^ 2) * t ^ (200 : ℕ) ≤ 1 / 4 := by
    have hmax_le : max 1 ((c_D * t)⁻¹ ^ 2) ≤ (1 + c_D⁻¹ ^ 2) * t⁻¹ ^ 2 := by
      have hti : 1 ≤ t⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ ht0).mpr ht1)
      refine max_le (by nlinarith [sq_nonneg c_D⁻¹]) ?_
      rw [mul_inv, mul_pow]; nlinarith [sq_nonneg c_D⁻¹, sq_nonneg t⁻¹]
    have hprod : (8 * C_in ^ 2 + 4) * max 1 ((c_D * t)⁻¹ ^ 2) * t ^ (200 : ℕ) ≤ (8 * C_in ^ 2 + 4) * (1 + c_D⁻¹ ^ 2) * t ^ (198 : ℕ) := by
      have h1' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le (by positivity : 0 ≤ 8 * C_in ^ 2 + 4)) (pow_nonneg ht0.le 200)
      have hsplit : t⁻¹ ^ 2 * t ^ (200 : ℕ) = t ^ (198 : ℕ) := by
        rw [show (200 : ℕ) = 198 + 2 by norm_num, pow_add]; field_simp [ht0.ne']
      calc (8 * C_in ^ 2 + 4) * max 1 ((c_D * t)⁻¹ ^ 2) * t ^ (200 : ℕ)
          ≤ (8 * C_in ^ 2 + 4) * ((1 + c_D⁻¹ ^ 2) * t⁻¹ ^ 2) * t ^ (200 : ℕ) := h1'
        _ = (8 * C_in ^ 2 + 4) * (1 + c_D⁻¹ ^ 2) * (t⁻¹ ^ 2 * t ^ (200 : ℕ)) := by ring
        _ = (8 * C_in ^ 2 + 4) * (1 + c_D⁻¹ ^ 2) * t ^ (198 : ℕ) := by rw [hsplit]
    have h198 : t ^ (198 : ℕ) ≤ t := hpow_le 198 (by omega)
    have hsub : 4 * ((8 * C_in ^ 2 + 4) * (1 + c_D⁻¹ ^ 2)) ≤ K6 := by
      have hnn : 0 ≤ 4 / c_D + c_D + 4 := by positivity
      dsimp only [K6]; linarith
    have hfin1 : (8 * C_in ^ 2 + 4) * (1 + c_D⁻¹ ^ 2) * t ^ (198 : ℕ) ≤ (8 * C_in ^ 2 + 4) * (1 + c_D⁻¹ ^ 2) * t :=
      mul_le_mul_of_nonneg_left h198 (by positivity)
    have hfin2 : 4 * ((8 * C_in ^ 2 + 4) * (1 + c_D⁻¹ ^ 2) * t) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right hsub ht0.le
      linarith only [hm, hK6]
    exact hprod.trans (by linarith only [hfin1, hfin2])
  exact ⟨htq, hcDt, ht1_bd t ht0 hlt1, h2C, h4, h5, h70, h170, h20, h200⟩

/-- **A Priori Cut-Box Resolvent Bound**:
for any prefix `T_ext ⊆ D.extCoords` (`|T_ext| ≤ t^{-(1+e_h)}`, `d(x, B) ≤ t^{-4}`), both before
(`useCore = false`) and after (`useCore = true`) installing the core, `cutSchrodingerMat L Q y E`
is invertible, symmetric, and has operator norm `≤ exp(t^{-1.06})`. -/
theorem cutBox_apriori_exp_bound {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (ht_ok : HeatAprioriClockOK D.c_D D.C_in D.C_met D.inp.t)
    (T_ext : Finset (Torus3D L)) (hT_sub : T_ext ⊆ D.extCoords)
    (hT_card : (T_ext.card : ℝ) ≤ D.inp.t ^ (-(1 + ehPar)))
    (hT_loc : ∀ x ∈ T_ext, ∃ b ∈ D.inp.B, (torusL1Dist L x b : ℝ) ≤ D.inp.t ^ (-4 : ℝ))
    (useCore : Bool) (y : Torus3D L → ℂ)
    (hy_bd : ∀ x ∈ D.inp.Q, ‖y x‖ ≤ D.C_in)
    (hreal : ∀ x ∈ D.inp.Q, x ∉ (if useCore then D.inp.A0 \ (D.inp.B ∪ T_ext) else D.inp.A0 \ T_ext) → (y x).im = 0)
    (hdamp : ∀ x ∈ (if useCore then D.inp.A0 \ (D.inp.B ∪ T_ext) else D.inp.A0 \ T_ext), D.c_D * D.inp.t ≤ -(y x).im)
    {E : ℝ} (hE : E ∈ Set.Icc D.E_lo D.E_hi) :
    let Op := cutSchrodingerMat L D.inp.Q y E
    Op * Op⁻¹ = 1 ∧ Op⁻¹ * Op = 1 ∧ (Op⁻¹)ᵀ = Op⁻¹ ∧
    OpNormLe Op⁻¹ (Real.exp (D.inp.t ^ (-(106 / 100 : ℝ)))) := by
  intro Op; have ht0 := D.inp.ht_pos; have htq := ht_ok.1; have hcDt := ht_ok.2.1; have ht1 : D.inp.t ≤ 1 := htq.trans (by norm_num)
  let S_add : Finset (Torus3D L) := if useCore then D.inp.B ∪ T_ext else T_ext
  let A : Finset (Torus3D L) := D.inp.A0 \ S_add
  have hA_eq : A = (if useCore then D.inp.A0 \ (D.inp.B ∪ T_ext) else D.inp.A0 \ T_ext) := by cases useCore <;> rfl
  have hAQ : A ⊆ D.inp.Q := Finset.sdiff_subset.trans D.inp.hA0_sub_Q
  have hS_card : (S_add.card : ℝ) ≤ 2 * D.inp.t ^ (-(103 / 100 : ℝ)) := by
    have hnu : D.inp.t ^ (-nuPar) ≤ D.inp.t ^ (-(103 / 100 : ℝ)) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold nuPar; norm_num)
    have heh : D.inp.t ^ (-(1 + ehPar)) ≤ D.inp.t ^ (-(103 / 100 : ℝ)) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ehPar; norm_num)
    cases useCore with
    | false => dsimp only [S_add]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith [hT_card, heh, Real.rpow_pos_of_pos ht0 (-(103 / 100 : ℝ))]
    | true =>
      dsimp only [S_add]; simp only [↓reduceIte]
      have hu : ((D.inp.B ∪ T_ext).card : ℝ) ≤ (D.inp.B.card : ℝ) + (T_ext.card : ℝ) := by exact_mod_cast Finset.card_union_le _ _
      linarith [hu, D.inp.hB_card, hT_card, hnu, heh]
  set B_met : ℝ := (D.C_met + 4) * D.inp.t ^ (-(103 / 100 : ℝ))
  have hBmet_nn : 0 ≤ B_met := by have := D.hCmet_nn; positivity
  have hL : 4 * (Nat.ceil (2 * B_met) + 1) + 2 < L := by
    have hc : (Nat.ceil (2 * B_met) : ℝ) < 2 * B_met + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (4 * (Nat.ceil (2 * B_met) + 1) + 2 : ℝ) ≤ 10 * (D.C_met + 4) * D.inp.t ^ (-(103 / 100 : ℝ)) + 20 := by
      dsimp only [B_met]; linarith [Real.rpow_pos_of_pos ht0 (-(103 / 100 : ℝ)), D.hCmet_nn]
    exact_mod_cast (h1.trans ht_ok.2.2.1).trans_lt D.hL_large
  have hno_cut : ∀ x ∈ D.inp.Q, x ∉ A → ∀ w : Torus3D L, torusAdj L x w → w ∈ D.inp.Q := fun x hxQ hxnotA w hadj => by
    by_cases hxA0 : x ∈ D.inp.A0
    · have hxS : x ∈ S_add := by by_contra hn; exact hxnotA (Finset.mem_sdiff.mpr ⟨hxA0, hn⟩)
      have h1le : (1 : ℝ) ≤ D.inp.t ^ (-4 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
      have hnear : ∃ b ∈ D.inp.B, (torusL1Dist L x b : ℝ) ≤ D.inp.t ^ (-4 : ℝ) := by
        cases useCore with
        | false => exact hT_loc x (by simpa [S_add] using hxS)
        | true =>
          rcases Finset.mem_union.mp (by simpa [S_add] using hxS) with hxB | hxT
          · exact ⟨x, hxB, by rw [torusL1Dist_self, Nat.cast_zero]; exact Real.rpow_nonneg ht0.le (-4 : ℝ)⟩
          · exact hT_loc x hxT
      rcases hnear with ⟨b, hbB, hxb⟩
      have htri : (torusL1Dist L w b : ℝ) ≤ (torusL1Dist L w x : ℝ) + (torusL1Dist L x b : ℝ) := by exact_mod_cast torusL1Dist_triangle L w x b
      have hwx : torusL1Dist L w x = 1 := by rw [torusL1Dist_comm]; exact hadj
      exact D.hB_nbhd b hbB w (by rw [hwx] at htri; push_cast at htri; linarith)
    · exact D.hno_cut_term x hxQ hxA0 w hadj
  have hQA_sub : D.inp.Q \ A = (D.inp.Q \ D.inp.A0) ∪ S_add := by
    ext x; simp only [A, Finset.mem_sdiff, Finset.mem_union]
    refine ⟨fun ⟨hxQ, hxnotA⟩ => if hA0 : x ∈ D.inp.A0 then Or.inr (by tauto) else Or.inl ⟨hxQ, hA0⟩,
      fun h => h.elim (fun ⟨hxQ, hx0⟩ => ⟨hxQ, fun ⟨h0, _⟩ => hx0 h0⟩) (fun hxS => ?_)⟩
    have hxA0 : x ∈ D.inp.A0 := by
      cases useCore with
      | false => exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hT_sub (by simpa [S_add] using hxS))).1).1
      | true =>
        rcases Finset.mem_union.mp (by simpa [S_add] using hxS) with hxB | hxT
        · exact D.inp.hB_sub_A0 hxB
        · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hT_sub hxT)).1).1
    exact ⟨D.inp.hA0_sub_Q hxA0, fun ⟨_, hn⟩ => hn hxS⟩
  have hmetric : ∀ x z : Torus3D L, (1 / 2 : ℝ) * (torusL1Dist L x z : ℝ) - B_met ≤ collapsedDist L (D.inp.Q \ A) x z := fun x z => by
    rw [hQA_sub]; have h1 := collapsedDist_union_ge_sub_two_card D.hL3 (D.inp.Q \ D.inp.A0) S_add x z
    have h0 := D.hmetric0 x z; dsimp only [B_met]; linarith
  have hreal' : ∀ x ∈ D.inp.Q, x ∉ A → (y x).im = 0 := hA_eq ▸ hreal
  have hdamp' : ∀ x ∈ A, D.c_D * D.inp.t ≤ -(y x).im := hA_eq ▸ hdamp
  obtain ⟨G, hAG, hGA, hGop⟩ := cutBox_apriori_resolvent_bound D.inp.Q A hAQ y E D.hcD_pos ht0
    (by linarith [D.hCin_ge1]) hBmet_nn hL hno_cut hy_bd hreal' hdamp' hmetric
  have hGeq : G = Op⁻¹ := (Matrix.inv_eq_right_inv hAG).symm
  subst hGeq
  have hsym : (Op⁻¹)ᵀ = Op⁻¹ := by
    have hAG' := hAG; have hGA' := hGA
    rw [cutSchrodingerMat_eq_shiftedDissipativeOp] at hAG' hGA'
    have hD_nn : ∀ x : {w // w ∈ D.inp.Q}, 0 ≤ cutBoxD D.inp.Q y x := fun x => by
      unfold cutBoxD; by_cases hxA : x.1 ∈ A
      · exact le_trans (mul_nonneg D.hcD_pos.le ht0.le) (hdamp' x.1 hxA)
      · rw [hreal' x.1 x.2 hxA, neg_zero]
    have hD_supp : ∀ x : {w // w ∈ D.inp.Q}, x ∉ qFilter D.inp.Q A → cutBoxD D.inp.Q y x = 0 := fun x hx => by
      unfold cutBoxD; rw [hreal' x.1 x.2 (by simpa [qFilter] using hx), neg_zero]
    exact (scattering_eq5_package (cutBoxH0 D.inp.Q y) (cutBoxH0_transpose D.inp.Q y) (cutBoxD D.inp.Q y) hD_nn
      (qFilter D.inp.Q A) hD_supp E Op⁻¹ hAG' hGA').1
  refine ⟨hAG, hGA, hsym, opNormLe_mono hGop ?_⟩
  set K : ℕ := Nat.ceil (2 * B_met) + 1
  set M : ℝ := Real.sqrt (D.inp.Q.card : ℝ) * (D.C_in + |E| + 6) ^ K
  have hE_abs : |E| ≤ D.C_in := abs_le.mpr ⟨by linarith [(abs_le.mp D.hE_bd.1).1, hE.1], by linarith [(abs_le.mp D.hE_bd.2).2, hE.2]⟩
  have hM_ge1 : 1 ≤ M := by
    have hQ1 : (1 : ℝ) ≤ (D.inp.Q.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr (D.inp.hB_ne.mono (D.inp.hB_sub_A0.trans D.inp.hA0_sub_Q)))
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hQ1) (one_le_pow₀ (by linarith [D.hCin_ge1, abs_nonneg E]))
  have hbase : D.C_in + |E| + 6 ≤ Real.exp (D.inp.t ^ (-(1 / 100 : ℝ))) :=
    le_trans (by linarith only [hE_abs] : D.C_in + |E| + 6 ≤ 2 * D.C_in + 6) ht_ok.2.2.2.1
  have hK_le : (K : ℝ) ≤ 2 * (D.C_met + 4) * D.inp.t ^ (-(103 / 100 : ℝ)) + 2 := by
    simp only [K, Nat.cast_add, Nat.cast_one]; linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * B_met by positivity)]
  have hM_exp : M ≤ Real.exp (15 * Replay.logClock D.inp.t + (K : ℝ) * D.inp.t ^ (-(1 / 100 : ℝ))) := by
    have hQ_exp : Real.sqrt (D.inp.Q.card : ℝ) ≤ Real.exp (15 * Replay.logClock D.inp.t) := by
      have h1 : Real.sqrt (D.inp.Q.card : ℝ) ≤ Real.sqrt (D.inp.t ^ (-30 : ℝ)) := Real.sqrt_le_sqrt D.inp.hQ_card
      have h2 : Real.sqrt (D.inp.t ^ (-30 : ℝ)) = Real.exp (15 * Replay.logClock D.inp.t) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le, Real.rpow_def_of_pos ht0]
        unfold Replay.logClock; rw [Real.log_div one_ne_zero ht0.ne', Real.log_one, zero_sub]; congr 1; ring
      linarith
    have hpow : (D.C_in + |E| + 6) ^ K ≤ Real.exp ((K : ℝ) * D.inp.t ^ (-(1 / 100 : ℝ))) :=
      (pow_le_pow_left₀ (by linarith [D.hCin_ge1, abs_nonneg E]) hbase K).trans_eq (by rw [← Real.exp_nat_mul])
    exact (mul_le_mul hQ_exp hpow (pow_nonneg (by linarith [D.hCin_ge1, abs_nonneg E]) K) (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm
  have h2ct_ge2 : (2 : ℝ) ≤ 2 / (D.c_D * D.inp.t) := (le_div_iff₀ (mul_pos D.hcD_pos ht0)).mpr (by linarith)
  have htot_M : 2 * M + M ^ 2 / (D.c_D * D.inp.t) ≤ Real.exp (Real.log (2 / (D.c_D * D.inp.t) + 2)) * M ^ 2 := by
    rw [Real.exp_log (by have := D.hcD_pos; positivity)]; have hM2 : M ≤ M ^ 2 := by nlinarith
    have h1 : 2 * M + M ^ 2 / (D.c_D * D.inp.t) ≤ (1 / (D.c_D * D.inp.t) + 2) * M ^ 2 := by rw [add_mul, one_div_mul_eq_div]; linarith
    have h2 : 1 / (D.c_D * D.inp.t) ≤ 2 / (D.c_D * D.inp.t) := div_le_div_of_nonneg_right (by norm_num) (mul_pos D.hcD_pos ht0).le
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg M))
  have hlog2 : Real.log (2 / (D.c_D * D.inp.t) + 2) ≤ 4 * Real.log (2 / (D.c_D * D.inp.t)) + 4 := by
    have hle : 2 / (D.c_D * D.inp.t) + 2 ≤ 2 * (2 / (D.c_D * D.inp.t)) := by linarith
    have h1 := Real.log_le_log (by have := D.hcD_pos; positivity) hle
    rw [Real.log_mul two_ne_zero (by have := D.hcD_pos; positivity)] at h1
    have h2l : Real.log 2 ≤ 4 := (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
    have hnn := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 / (D.c_D * D.inp.t)); linarith
  have hM2_exp : M ^ 2 ≤ Real.exp (30 * Replay.logClock D.inp.t + 2 * (K : ℝ) * D.inp.t ^ (-(1 / 100 : ℝ))) := by
    calc M ^ 2 ≤ (Real.exp (15 * Replay.logClock D.inp.t + (K : ℝ) * D.inp.t ^ (-(1 / 100 : ℝ)))) ^ 2 := pow_le_pow_left₀ (by linarith) hM_exp 2
      _ = Real.exp (30 * Replay.logClock D.inp.t + 2 * (K : ℝ) * D.inp.t ^ (-(1 / 100 : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hprod_K : 2 * (K : ℝ) * D.inp.t ^ (-(1 / 100 : ℝ)) ≤ 4 * (D.C_met + 5) * D.inp.t ^ (-(104 / 100 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le zero_le_two) (Real.rpow_nonneg ht0.le (-(1 / 100 : ℝ)))
    have hadd : D.inp.t ^ (-(103 / 100 : ℝ)) * D.inp.t ^ (-(1 / 100 : ℝ)) = D.inp.t ^ (-(104 / 100 : ℝ)) := by rw [← Real.rpow_add ht0]; congr 1; norm_num
    have h1le : D.inp.t ^ (-(1 / 100 : ℝ)) ≤ D.inp.t ^ (-(104 / 100 : ℝ)) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num)
    calc 2 * (K : ℝ) * D.inp.t ^ (-(1 / 100 : ℝ)) ≤ (4 * (D.C_met + 4) * D.inp.t ^ (-(103 / 100 : ℝ)) + 4) * D.inp.t ^ (-(1 / 100 : ℝ)) := by linarith
      _ = 4 * (D.C_met + 4) * (D.inp.t ^ (-(103 / 100 : ℝ)) * D.inp.t ^ (-(1 / 100 : ℝ))) + 4 * D.inp.t ^ (-(1 / 100 : ℝ)) := by ring
      _ ≤ 4 * (D.C_met + 5) * D.inp.t ^ (-(104 / 100 : ℝ)) := by rw [hadd]; linarith
  refine htot_M.trans ((mul_le_mul_of_nonneg_left hM2_exp (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hfinal := ht_ok.2.2.2.2.1; linarith only [hlog2, hprod_K, hfinal]

/-- **Dyadic Initial Cell Family**:
produces `≤ M_init` cells `(a, b, ρ)` covering `[D.E_lo, D.E_hi]` on which `G⁰(E)` obeys
`ρ ‖G⁰(E)‖_op ≤ t^{5900}` and `‖(G⁰(E') - G⁰(E))_{A₀ A₀}‖_op ≤ t^{5800}`. -/
theorem exists_initDyadicCells {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (ht_ok : HeatAprioriClockOK D.c_D D.C_in D.C_met D.inp.t) :
    let M_init : ℕ := Nat.ceil (D.C_in * D.inp.t ^ (-6040 : ℝ)) + 1
    ∃ cells : Fin M_init → Option (ℝ × ℝ × ℝ),
      (∀ idx c, cells idx = some c →
        D.E_lo ≤ c.1 ∧ c.1 ≤ c.2.1 ∧ c.2.1 ≤ D.E_hi ∧ 0 < c.2.2 ∧ c.2.2 ≤ 1 ∧ c.2.1 - c.1 ≤ c.2.2 ∧
        (∃ C_G0 : ℝ, 0 ≤ C_G0 ∧ c.2.2 * C_G0 ≤ D.inp.t ^ (5900 : ℕ) ∧
          ∀ E ∈ Set.Icc c.1 c.2.1, OpNormLe (cutSchrodingerMat L D.inp.Q D.inp.y0 E)⁻¹ C_G0) ∧
        (∀ E ∈ Set.Icc c.1 c.2.1, ∀ E' ∈ Set.Icc c.1 c.2.1,
          OpNormLe (submat ((cutSchrodingerMat L D.inp.Q D.inp.y0 E')⁻¹ -
            (cutSchrodingerMat L D.inp.Q D.inp.y0 E)⁻¹) (qFilter D.inp.Q D.inp.A0) (qFilter D.inp.Q D.inp.A0))
            (D.inp.t ^ (5800 : ℕ)))) ∧
      (∀ E ∈ Set.Icc D.E_lo D.E_hi, ∃ idx c, cells idx = some c ∧ E ∈ Set.Icc c.1 c.2.1) := by
  classical
  intro M_init; have ht0 := D.inp.ht_pos; have htq := ht_ok.1; have ht1 : D.inp.t ≤ 1 := htq.trans (by norm_num)
  have hD_nn : ∀ x : {w // w ∈ D.inp.Q}, 0 ≤ cutBoxD D.inp.Q D.inp.y0 x := fun x => by
    unfold cutBoxD; by_cases hx : x.1 ∈ D.inp.A0
    · exact le_trans (mul_nonneg D.hcD_pos.le ht0.le) (D.hdamp_A0 x.1 hx).1
    · rw [D.hreal_T0 x.1 x.2 hx, neg_zero]
  have hD_supp : ∀ x : {w // w ∈ D.inp.Q}, x ∉ qFilter D.inp.Q D.inp.A0 → cutBoxD D.inp.Q D.inp.y0 x = 0 := fun x hx => by
    simp [cutBoxD, D.hreal_T0 x.1 x.2 (by simpa [qFilter] using hx)]
  obtain ⟨μ, hμ_lo, hμ_hi⟩ := dissipative_spectral_resolvent_bound (cutBoxH0 D.inp.Q D.inp.y0)
    (cutBoxH0_transpose D.inp.Q D.inp.y0) (cutBoxD D.inp.Q D.inp.y0) hD_nn (qFilter D.inp.Q D.inp.A0) hD_supp
  let d_min : ℝ := (Real.exp (D.inp.t ^ (-(106 / 100 : ℝ))))⁻¹
  have hd_pos : 0 < d_min := inv_pos.mpr (Real.exp_pos _)
  have hd_le1 : d_min ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp (Real.rpow_nonneg ht0.le _))
  obtain ⟨S, hS_card, hS_mem, hS_cov⟩ := dyadic_initial_cell_partition D.E_lo D.E_hi d_min D.inp.t
    D.hE_lt.le hd_pos hd_le1 ht0 (htq.trans (by norm_num)) μ
  have hcard_le : S.card ≤ M_init := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [← Real.exp_le_exp, Real.exp_log zero_lt_two]
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith only [exp_one_bounds.2, Real.exp_pos (1 / 2), hsq]
    have hlogd : Real.log (1 / d_min) = D.inp.t ^ (-(106 / 100 : ℝ)) := by simp [d_min]
    have hKb : ((Nat.ceil (Real.log (1 / d_min) / Real.log 2) + 2 : ℕ) : ℝ) ≤ 4 * D.inp.t ^ (-(106 / 100 : ℝ)) + 5 := by
      rw [hlogd]; push_cast
      have hdiv : D.inp.t ^ (-(106 / 100 : ℝ)) / Real.log 2 ≤ 2 * D.inp.t ^ (-(106 / 100 : ℝ)) := by
        rw [div_le_iff₀ (Real.log_pos one_lt_two)]; nlinarith [Real.rpow_nonneg ht0.le (-(106 / 100 : ℝ))]
      linarith [Nat.ceil_lt_add_one (div_nonneg (Real.rpow_nonneg ht0.le (-(106 / 100 : ℝ))) (Real.log_pos one_lt_two).le)]
    have hElen : D.E_hi - D.E_lo ≤ 2 * D.C_in := by linarith [(abs_le.mp D.hE_bd.1).1, (abs_le.mp D.hE_bd.2).2]
    have ht6 : D.inp.t ^ (-6000 : ℝ) = (D.inp.t ^ (6000 : ℕ))⁻¹ := by rw [Real.rpow_neg ht0.le, show (6000 : ℝ) = ((6000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1ge : (1 : ℝ) ≤ D.inp.t ^ (-6000 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
    have hterm1 : (D.E_hi - D.E_lo) / D.inp.t ^ (6000 : ℕ) + 2 ≤ (2 * D.C_in + 2) * D.inp.t ^ (-6000 : ℝ) := by
      rw [div_eq_mul_inv, ← ht6]; nlinarith [D.hCin_ge1]
    have hterm2 : 4 / D.inp.t ^ (6000 : ℕ) + 2 ≤ 6 * D.inp.t ^ (-6000 : ℝ) := by rw [div_eq_mul_inv, ← ht6]; linarith
    have hQcard : (Fintype.card {x // x ∈ D.inp.Q} : ℝ) ≤ D.inp.t ^ (-30 : ℝ) := by simpa [Fintype.card_coe] using D.inp.hQ_card
    have hS_r : (S.card : ℝ) ≤ (M_init : ℝ) := by
      have hmul : ((Nat.ceil (Real.log (1 / d_min) / Real.log 2) + 2 : ℕ) : ℝ) * (Fintype.card {x // x ∈ D.inp.Q} : ℝ) * (4 / D.inp.t ^ (6000 : ℕ) + 2) ≤
          (4 * D.inp.t ^ (-(106 / 100 : ℝ)) + 5) * D.inp.t ^ (-30 : ℝ) * (6 * D.inp.t ^ (-6000 : ℝ)) :=
        mul_le_mul (mul_le_mul hKb hQcard (Nat.cast_nonneg _) (by positivity)) hterm2 (by positivity) (by positivity)
      have hceil_le : D.C_in * D.inp.t ^ (-6040 : ℝ) + 1 ≤ (M_init : ℝ) := by
        simp only [M_init, Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil (D.C_in * D.inp.t ^ (-6040 : ℝ))]
      linarith [hS_card, hterm1, hmul, ht_ok.2.2.2.2.2.1]
    exact_mod_cast hS_r
  let e := S.equivFin
  let cells : Fin M_init → Option (ℝ × ℝ × ℝ) := fun idx =>
    if h : idx.val < S.card then
      let c := (e.symm ⟨idx.val, h⟩).1
      some (c.1, c.2.1, D.inp.t ^ (6000 : ℕ) * c.2.2)
    else none
  have hap0 : ∀ E ∈ Set.Icc D.E_lo D.E_hi,
      cutSchrodingerMat L D.inp.Q D.inp.y0 E * (cutSchrodingerMat L D.inp.Q D.inp.y0 E)⁻¹ = 1 ∧
      (cutSchrodingerMat L D.inp.Q D.inp.y0 E)⁻¹ * cutSchrodingerMat L D.inp.Q D.inp.y0 E = 1 ∧
      OpNormLe (cutSchrodingerMat L D.inp.Q D.inp.y0 E)⁻¹ (Real.exp (D.inp.t ^ (-(106 / 100 : ℝ)))) := fun E hE => by
    have h := cutBox_apriori_exp_bound D ht_ok ∅ (Finset.empty_subset _) (by simp; positivity)
      (fun _ hx => absurd hx (Finset.notMem_empty _)) false D.inp.y0 D.hy0_bd
      (fun x hxQ hxnot => D.hreal_T0 x hxQ (by simpa using hxnot))
      (fun x hx => (D.hdamp_A0 x (by simpa using hx)).1) hE
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  refine ⟨cells, fun idx c hc => ?_, fun E hE => ?_⟩
  · dsimp only [cells] at hc; split_ifs at hc with hlt
    · simp only [Option.some.injEq] at hc; subst hc
      set p := (e.symm ⟨idx.val, hlt⟩).1
      obtain ⟨hlo, hle, hhi, hd0, hd1, hlen, hdist⟩ := hS_mem p (e.symm ⟨idx.val, hlt⟩).2
      have hρ_pos : 0 < D.inp.t ^ (6000 : ℕ) * p.2.2 := mul_pos (pow_pos ht0 6000) hd0
      have hρ_le1 : D.inp.t ^ (6000 : ℕ) * p.2.2 ≤ 1 :=
        (mul_le_mul (pow_le_one₀ ht0.le ht1) hd1 hd0.le zero_le_one).trans_eq (one_mul 1)
      let C_G0 : ℝ := 4 * (D.inp.Q.card : ℝ) / p.2.2
      have hCG0_nn : 0 ≤ C_G0 := by positivity
      have h6000 : D.inp.t ^ (6000 : ℕ) = D.inp.t ^ (6000 : ℝ) := (Real.rpow_natCast D.inp.t 6000).symm
      have h5900 : D.inp.t ^ (5900 : ℕ) = D.inp.t ^ (5900 : ℝ) := (Real.rpow_natCast D.inp.t 5900).symm
      have h5800 : D.inp.t ^ (5800 : ℕ) = D.inp.t ^ (5800 : ℝ) := (Real.rpow_natCast D.inp.t 5800).symm
      have h70r : D.inp.t ^ (70 : ℕ) = D.inp.t ^ (70 : ℝ) := (Real.rpow_natCast D.inp.t 70).symm
      have h170r : D.inp.t ^ (170 : ℕ) = D.inp.t ^ (170 : ℝ) := (Real.rpow_natCast D.inp.t 170).symm
      have hcancel_G0 : D.inp.t ^ (6000 : ℕ) * p.2.2 * C_G0 = 4 * (D.inp.Q.card : ℝ) * D.inp.t ^ (6000 : ℕ) := by
        dsimp only [C_G0]; rw [mul_assoc, mul_div_cancel₀ _ hd0.ne', mul_comm]
      have hρC : D.inp.t ^ (6000 : ℕ) * p.2.2 * C_G0 ≤ D.inp.t ^ (5900 : ℕ) := by
        rw [hcancel_G0]
        have h1 : 4 * (D.inp.Q.card : ℝ) * D.inp.t ^ (6000 : ℕ) ≤ 4 * D.inp.t ^ (-30 : ℝ) * D.inp.t ^ (6000 : ℕ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left D.inp.hQ_card (by norm_num)) (pow_nonneg ht0.le _)
        have h2 : 4 * D.inp.t ^ (-30 : ℝ) * D.inp.t ^ (6000 : ℕ) = (4 * D.inp.t ^ (70 : ℕ)) * D.inp.t ^ (5900 : ℕ) := by
          rw [h6000, h70r, h5900, mul_assoc, ← Real.rpow_add ht0, mul_assoc, ← Real.rpow_add ht0]; congr 2; norm_num
        rw [h2] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_right ht_ok.2.2.2.2.2.2.1 (pow_nonneg ht0.le 5900)).trans_eq (one_mul _))
      have hG0_op : ∀ E ∈ Set.Icc p.1 p.2.1, OpNormLe (cutSchrodingerMat L D.inp.Q D.inp.y0 E)⁻¹ C_G0 := fun E hEp => by
        have hE' : E ∈ Set.Icc D.E_lo D.E_hi := ⟨hlo.trans hEp.1, hEp.2.trans hhi⟩
        obtain ⟨hR, hL, _⟩ := hap0 E hE'
        rw [cutSchrodingerMat_eq_shiftedDissipativeOp] at hR hL ⊢
        have hsp := (hμ_hi E ((1 / 2 : ℝ) * p.2.2) _ (by positivity) (hdist E hEp) hR hL).2
        have hce : 2 * (Fintype.card {x // x ∈ D.inp.Q} : ℝ) / ((1 / 2 : ℝ) * p.2.2) = C_G0 := by
          rw [Fintype.card_coe]; dsimp only [C_G0]; field_simp [hd0.ne']; ring
        exact hce ▸ hsp
      refine ⟨hlo, hle, hhi, hρ_pos, hρ_le1, hlen, ⟨C_G0, hCG0_nn, hρC, hG0_op⟩, fun E hEp E' hEp' => ?_⟩
      obtain ⟨hR, hL, _⟩ := hap0 E ⟨hlo.trans hEp.1, hEp.2.trans hhi⟩
      obtain ⟨hR', hL', _⟩ := hap0 E' ⟨hlo.trans hEp'.1, hEp'.2.trans hhi⟩
      have hG0E := hG0_op E hEp; have hG0E' := hG0_op E' hEp'
      simp_rw [cutSchrodingerMat_eq_shiftedDissipativeOp] at hR hL hR' hL' hG0E hG0E' ⊢
      have hEeq : E + (E' - E) = E' := by ring
      have hsh := (resolvent_energy_shift_bound (cutBoxH0 D.inp.Q D.inp.y0) (cutBoxH0_transpose D.inp.Q D.inp.y0)
        (cutBoxD D.inp.Q D.inp.y0) hD_nn (qFilter D.inp.Q D.inp.A0) hD_supp D.hcD_pos ht0
        (fun x hx => (D.hdamp_A0 x.1 (by simpa [qFilter] using hx)).1) E (E' - E) _ _ hR hL
        (hEeq.symm ▸ hR') (hEeq.symm ▸ hL') hG0E hG0E').2.2
      refine opNormLe_mono hsh ?_
      rw [Real.sqrt_mul_self hCG0_nn]
      have hw : |E' - E| ≤ D.inp.t ^ (6000 : ℕ) * p.2.2 :=
        (abs_le.mpr ⟨by linarith only [hEp.2, hEp'.1], by linarith only [hEp.1, hEp'.2]⟩).trans hlen
      have h1 : |E' - E| * C_G0 ≤ 4 * D.inp.t ^ (-30 : ℝ) * D.inp.t ^ (6000 : ℕ) := by
        have hm := mul_le_mul_of_nonneg_right hw hCG0_nn
        rw [hcancel_G0] at hm; exact hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left D.inp.hQ_card (by norm_num)) (pow_nonneg ht0.le _))
      have h2 : 4 * D.inp.t ^ (-30 : ℝ) * D.inp.t ^ (6000 : ℕ) * (D.c_D * D.inp.t)⁻¹ =
          (4 * (D.c_D * D.inp.t)⁻¹ * D.inp.t ^ (170 : ℕ)) * D.inp.t ^ (5800 : ℕ) := by
        rw [h6000, h170r, h5800]
        calc 4 * D.inp.t ^ (-30 : ℝ) * D.inp.t ^ (6000 : ℝ) * (D.c_D * D.inp.t)⁻¹
            = 4 * (D.c_D * D.inp.t)⁻¹ * (D.inp.t ^ (-30 : ℝ) * D.inp.t ^ (6000 : ℝ)) := by ring
          _ = 4 * (D.c_D * D.inp.t)⁻¹ * (D.inp.t ^ (170 : ℝ) * D.inp.t ^ (5800 : ℝ)) := by rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 2; norm_num
          _ = _ := by ring
      exact (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (mul_pos D.hcD_pos ht0).le)).trans
        (by rw [h2]; exact (mul_le_mul_of_nonneg_right ht_ok.2.2.2.2.2.2.2.1 (pow_nonneg ht0.le 5800)).trans_eq (one_mul _))
  · obtain ⟨_, hL, hGop⟩ := hap0 E hE
    rw [cutSchrodingerMat_eq_shiftedDissipativeOp] at hL hGop
    have hdE : ∀ r, d_min ≤ ‖μ r - (E : ℂ)‖ := hμ_lo E _ _ (Real.exp_pos _) hGop hL
    obtain ⟨c, hcS, hEc⟩ := hS_cov E hE hdE
    let k := e ⟨c, hcS⟩
    refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hcard_le⟩, (c.1, c.2.1, D.inp.t ^ (6000 : ℕ) * c.2.2), ?_, hEc⟩
    dsimp only [cells]; rw [dite_eq_left k.isLt]
    have hsym : e.symm ⟨k.val, k.isLt⟩ = ⟨c, hcS⟩ := by simp [k]
    simp [hsym]

/-- **Pole-Avoidance Child Subdivision Wrapper**:
for a completed post-core Hamiltonian `y_sharp` on `[a, b] ⊆ [D.E_lo, D.E_hi]` at tolerance `α > 0`,
produces `≤ M_child` child intervals of length `≤ α` such that every `E ∈ [a, b]` outside all
children satisfies `OpNormLe (G_sharp E) (α⁻¹)` (i.e. `α ‖G_sharp(E)‖_op ≤ 1`). -/
theorem exists_childSubdiv {L : ℕ} [NeZero L] (D : HeatEntryData L)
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
  have hcard_le : S.card ≤ M_child := by
    have h1ge : (1 : ℝ) ≤ D.inp.t ^ (-50 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num)
    have hQcard : (Fintype.card {x // x ∈ D.inp.Q} : ℝ) ≤ D.inp.t ^ (-30 : ℝ) := by simpa [Fintype.card_coe] using D.inp.hQ_card
    have hSr : (S.card : ℝ) ≤ 4 * D.inp.t ^ (-80 : ℝ) := by
      have h1 : (S.card : ℝ) ≤ D.inp.t ^ (-30 : ℝ) * (4 * D.inp.t ^ (-50 : ℝ)) :=
        hS_card.trans (mul_le_mul hQcard (by linarith) (by positivity) (by positivity))
      refine h1.trans_eq ?_; rw [mul_left_comm, ← Real.rpow_add ht0]; congr 2; norm_num
    have hceil : 4 * D.inp.t ^ (-80 : ℝ) ≤ (M_child : ℝ) := by
      simp only [M_child, Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil (4 * D.inp.t ^ (-80 : ℝ))]
    exact_mod_cast hSr.trans hceil
  let e := S.equivFin
  let children : Fin M_child → Option (ℝ × ℝ) := fun idx =>
    if h : idx.val < S.card then some (e.symm ⟨idx.val, h⟩).1 else none
  refine ⟨children, fun idx p hp => ?_, fun E hE hout => ?_⟩
  · dsimp only [children] at hp; split_ifs at hp with hlt
    simp only [Option.some.injEq] at hp; subst hp; exact hS_mem _ (e.symm ⟨idx.val, hlt⟩).2
  · have houtS : ∀ p ∈ S, E ∉ Set.Icc p.1 p.2 := fun p hpS => by
      let k := e ⟨p, hpS⟩
      have hck : children ⟨k.val, lt_of_lt_of_le k.isLt hcard_le⟩ = some p := by
        dsimp only [children]; rw [dite_eq_left k.isLt]
        have hsym : e.symm ⟨k.val, k.isLt⟩ = ⟨p, hpS⟩ := by simp [k]
        simp [hsym]
      exact hout ⟨k.val, lt_of_lt_of_le k.isLt hcard_le⟩ p hck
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
    rw [cutSchrodingerMat_eq_shiftedDissipativeOp]
    exact opNormLe_mono hsp hbd

/-! ### 2B. Regularized Gram Positivity, Continuity & Continuous Ridge First-Crossing -/

/-- Positive definiteness of cut-box `regMat X P β α` for any invertible `G`, `β ≥ 0`, `α > 0`. -/
lemma regMat_posDef_cutBox {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (T_ext : Finset (Torus3D L)) (y : Torus3D L → ℂ) (E : ℝ)
    (G : Matrix {x // x ∈ D.inp.Q} {x // x ∈ D.inp.Q} ℂ)
    (hAG : cutSchrodingerMat L D.inp.Q y E * G = 1)
    (hB_damp : ∀ b ∈ D.inp.B, 0 < -(y b).im) {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 < α) :
    let R_Q := qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))
    let B_Q := qFilter D.inp.Q D.inp.B
    (regMat (cutBoxX D.inp.Q y R_Q B_Q G) (weightedGreenCol (cutBoxD D.inp.Q y) B_Q G) β α).PosDef :=
  regMat_posDef_of_P_inj _ _ hβ hα
    (weightedGreenCol_inj hAG (cutBoxD D.inp.Q y) (qFilter D.inp.Q D.inp.B)
      fun x hx => hB_damp x.1 (by simpa [qFilter] using hx))

/-- Exact representation `rowScore X P β α hM i = ((X * (regMat X P β α)⁻¹ * Xᴴ) i i).re`. -/
lemma rowScore_eq_inv_diag_re {Ω R B : Type*} [Fintype Ω] [Fintype R] [Fintype B] [DecidableEq B]
    (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hM : (regMat X P β α).PosDef) (i : R) :
    rowScore X P β α hM i = ((X * (regMat X P β α)⁻¹ * Xᴴ) i i).re := by
  have hdiag := (rowScore_basic_bounds X P hβ hα hM).2.2.1 i
  have hH : (posDefInvSqrt (regMat X P β α) hM)ᴴ = posDefInvSqrt (regMat X P β α) hM :=
    posDefInvSqrt_isHermitian _ hM
  have hinv : posDefInvSqrt (regMat X P β α) hM * posDefInvSqrt (regMat X P β α) hM = (regMat X P β α)⁻¹ :=
    (Matrix.inv_eq_right_inv (posDef_mul_invSqrt_sq (regMat X P β α) hM)).symm
  have hU : scoreMat X P β α hM * (scoreMat X P β α hM)ᴴ = X * (regMat X P β α)⁻¹ * Xᴴ := by
    unfold scoreMat; rw [Matrix.conjTranspose_mul, hH, ← Matrix.mul_assoc, Matrix.mul_assoc X, hinv]
  rw [hU] at hdiag; exact_mod_cast congrArg Complex.re hdiag

/-- Continuity of `s ↦ ((X * (regMat X P (β s) (α s))⁻¹ * Xᴴ) i i).re` along any continuous
positive-definite parameter curve `s ↦ (β s, α s)`. -/
lemma rowScore_continuousOn_curve {Ω R B : Type*} [Fintype Ω] [Fintype R] [Fintype B] [DecidableEq B]
    (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) (S : Set ℝ) (β α : ℝ → ℝ)
    (hβ_cont : ContinuousOn β S) (hα_cont : ContinuousOn α S)
    (hM : ∀ s ∈ S, (regMat X P (β s) (α s)).PosDef) (i : R) :
    ContinuousOn (fun s => ((X * (regMat X P (β s) (α s))⁻¹ * Xᴴ) i i).re) S := by
  have hM_ent : ∀ a b : B, ContinuousOn (fun s => regMat X P (β s) (α s) a b) S := fun a b => by
    unfold regMat; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn hβ_cont).mul continuousOn_const)).add
      ((Complex.continuous_ofReal.comp_continuousOn hα_cont).mul continuousOn_const)
  have hdet : ContinuousOn (fun s => (regMat X P (β s) (α s)).det) S := by
    simp_rw [Matrix.det_apply]
    exact continuousOn_finsetSum _ fun σ _ =>
      (continuousOn_finsetProd _ fun r _ => hM_ent (σ r) r).const_smul _
  have hadj : ∀ a b : B, ContinuousOn (fun s => (regMat X P (β s) (α s)).adjugate a b) S := fun a b => by
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine continuousOn_finsetSum _ fun σ _ => (continuousOn_finsetProd _ fun r _ => ?_).const_smul _
    simp only [Matrix.updateRow_apply]; split_ifs
    · exact continuousOn_const
    · exact hM_ent (σ r) r
  have hinv_ent : ∀ a b : B, ContinuousOn (fun s => (regMat X P (β s) (α s))⁻¹ a b) S := fun a b => by
    have heq : ∀ s, (regMat X P (β s) (α s))⁻¹ a b = ((regMat X P (β s) (α s)).det)⁻¹ * (regMat X P (β s) (α s)).adjugate a b := fun s => by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    simp_rw [heq]
    refine (hdet.inv₀ fun s hs => ?_).mul (hadj a b)
    have h1 := congrArg Matrix.det (posDef_mul_invSqrt_sq (regMat X P (β s) (α s)) (hM s hs))
    rw [Matrix.det_mul, Matrix.det_one] at h1; exact left_ne_zero_of_mul_eq_one h1
  refine Complex.continuous_re.comp_continuousOn ?_
  simp only [Matrix.mul_apply]
  exact continuousOn_finsetSum _ fun b _ =>
    (continuousOn_finsetSum _ fun a _ => continuousOn_const.mul (hinv_ent a b)).mul continuousOn_const

/-- **Continuous First-Crossing Lemma for Finite Families**:
given continuous functions `f : ι → ℝ → ℝ` on `[0, 1]` with `∀ i, f i 0 ≤ thr`,
either `∀ i, f i 1 < thr`, OR there exists a first crossing `sStar ∈ [0, 1]` where `∀ i, f i sStar ≤ thr`
and `∃ i, f i sStar = thr`. -/
lemma continuous_monotone_first_crossing {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (thr : ℝ)
    (hcont : ∀ i, ContinuousOn (f i) (Set.Icc 0 1))
    (h0 : ∀ i, f i 0 ≤ thr) :
    (∀ i, f i 1 < thr) ∨ (∃ s ∈ Set.Icc (0 : ℝ) 1, (∀ i, f i s ≤ thr) ∧ ∃ i, f i s = thr) := by
  by_cases hall : ∀ i, f i 1 < thr
  · exact Or.inl hall
  · push Not at hall; obtain ⟨i₁, hi₁⟩ := hall
    let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | ∃ i, thr ≤ f i s}
    have hS_ne : S.Nonempty := ⟨1, ⟨by norm_num, le_rfl⟩, i₁, hi₁⟩
    have hS_cl : IsClosed S := by
      have heq : S = ⋃ i : ι, (Set.Icc (0 : ℝ) 1 ∩ {s | thr ≤ f i s}) := by ext s; simp [S]
      rw [heq]; refine isClosed_iUnion_of_finite fun i => ?_
      have h1 := (hcont i).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := thr))
      simpa [Set.preimage, Set.mem_Ici] using h1
    have hS_bdd : BddBelow S := ⟨0, fun _ hs => hs.1.1⟩
    set sStar : ℝ := sInf S
    have hs_mem : sStar ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
    obtain ⟨hsIcc, iStar, hiStar⟩ := hs_mem
    have hle : ∀ i, f i sStar ≤ thr := fun i => by
      by_cases hs0 : sStar = 0
      · rw [hs0]; exact h0 i
      · have hs_pos : 0 < sStar := lt_of_le_of_ne hsIcc.1 (Ne.symm hs0)
        let seq : ℕ → ℝ := fun n => sStar * (1 - 1 / ((n : ℝ) + 2))
        have hseq_lt : ∀ n, seq n < sStar := fun n => by
          dsimp only [seq]; have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
          nlinarith
        have hseq_Icc : ∀ n, seq n ∈ Set.Icc (0 : ℝ) 1 := fun n => by
          have h1 : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
          exact ⟨mul_nonneg hs_pos.le (by linarith), (hseq_lt n).le.trans hsIcc.2⟩
        have hseq_bd : ∀ n, f i (seq n) ≤ thr := fun n => by
          by_contra hgt; push Not at hgt
          have hmemS : seq n ∈ S := ⟨hseq_Icc n, i, hgt.le⟩
          exact not_lt_of_ge (csInf_le hS_bdd hmemS) (hseq_lt n)
        have hseq_tend : Tendsto seq atTop (𝓝[Set.Icc 0 1] sStar) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall hseq_Icc)
          have h1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          simpa [seq] using tendsto_const_nhds.mul h1
        exact le_of_tendsto ((hcont i sStar hsIcc).tendsto.comp hseq_tend) (Eventually.of_forall hseq_bd)
    exact Or.inr ⟨sStar, hsIcc, hle, iStar, le_antisymm (hle iStar) hiStar⟩

/-- **Continuous Ridge Descent**:
from `(β, τ)` with `0 ≤ β`, `0 < τ_next ≤ τ`, `0 < ρ`, and all active exterior scores `≤ 2 l`,
descends `β → 0` then `τ → τ_next` to either the exact first contact `rowScore x = 2 l`
(automatically proving `x ∈ D.extCoords` via `heat_exterior_contact_location`!) or the
checkpoint `(0, τ_next)` with all scores `≤ 2 l`, proving `scorePotential` is nonincreasing. -/
theorem advance_ridge_exists {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (T_ext : Finset (Torus3D L)) (hT_sub : T_ext ⊆ D.extCoords)
    (y : Torus3D L → ℂ) (E : ℝ) (G : Matrix {x // x ∈ D.inp.Q} {x // x ∈ D.inp.Q} ℂ)
    (hdamp : ∀ x ∈ D.inp.A0 \ T_ext, D.c_D * D.inp.t ≤ -(y x).im ∧ -(y x).im ≤ D.C_in * D.inp.t)
    (hAG : cutSchrodingerMat L D.inp.Q y E * G = 1)
    {ρ β τ τ_next : ℝ} (hρ : 0 < ρ) (hβ : 0 ≤ β) (hτn : 0 < τ_next) (hτ_le : τ_next ≤ τ)
    (hloc : ∀ (i : {x // x ∈ qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))}) {β' α' : ℝ}
      (_hβ' : 0 ≤ β') (_hα' : 0 ≤ α')
      (hM' : (regMat (cutBoxX D.inp.Q y (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) G)
        (weightedGreenCol (cutBoxD D.inp.Q y) (qFilter D.inp.Q D.inp.B) G) β' α').PosDef),
      2 * D.inp.t ^ (1 + ePar) ≤ rowScore _ _ β' α' hM' i →
      ∃ b ∈ D.inp.B, (torusL1Dist L i.1.1 b : ℝ) ≤ (1 / 2 : ℝ) * D.inp.t ^ (-4 : ℝ))
    (hinit : ∀ i, rowScore (cutBoxX D.inp.Q y (qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))) (qFilter D.inp.Q D.inp.B) G)
      (weightedGreenCol (cutBoxD D.inp.Q y) (qFilter D.inp.Q D.inp.B) G) β (ρ * τ)
      (regMat_posDef_cutBox D T_ext y E G hAG (fun b hb => lt_of_lt_of_le (mul_pos D.hcD_pos D.inp.ht_pos)
        (hdamp b (Finset.mem_sdiff.mpr ⟨D.inp.hB_sub_A0 hb, fun hT => (Finset.mem_sdiff.mp (hT_sub hT)).2 hb⟩)).1) hβ (mul_pos hρ (hτn.trans_le hτ_le))) i ≤
      2 * D.inp.t ^ (1 + ePar)) :
    let R_Q := qFilter D.inp.Q (D.inp.A0 \ (D.inp.B ∪ T_ext))
    let B_Q := qFilter D.inp.Q D.inp.B
    let X := cutBoxX D.inp.Q y R_Q B_Q G
    let P := weightedGreenCol (cutBoxD D.inp.Q y) B_Q G
    let l := D.inp.t ^ (1 + ePar)
    let hBd : ∀ b ∈ D.inp.B, 0 < -(y b).im := fun b hb => lt_of_lt_of_le (mul_pos D.hcD_pos D.inp.ht_pos)
      (hdamp b (Finset.mem_sdiff.mpr ⟨D.inp.hB_sub_A0 hb, fun hT => (Finset.mem_sdiff.mp (hT_sub hT)).2 hb⟩)).1
    let hM0 := regMat_posDef_cutBox D T_ext y E G hAG hBd hβ (mul_pos hρ (hτn.trans_le hτ_le))
    (∃ (β' τ' : ℝ) (hβ' : 0 ≤ β') (hτ' : 0 < τ') (x : {w // w ∈ R_Q}),
      β' ≤ β ∧ τ_next ≤ τ' ∧ τ' ≤ τ ∧
      x.1.1 ∈ D.extCoords ∧ x.1.1 ∉ T_ext ∧
      (∃ b ∈ D.inp.B, (torusL1Dist L x.1.1 b : ℝ) ≤ (1 / 2 : ℝ) * D.inp.t ^ (-4 : ℝ)) ∧
      (∀ i, rowScore X P β' (ρ * τ') (regMat_posDef_cutBox D T_ext y E G hAG hBd hβ' (mul_pos hρ hτ')) i ≤ 2 * l) ∧
      rowScore X P β' (ρ * τ') (regMat_posDef_cutBox D T_ext y E G hAG hBd hβ' (mul_pos hρ hτ')) x = 2 * l ∧
      scorePotential X P β' (ρ * τ') l (regMat_posDef_cutBox D T_ext y E G hAG hBd hβ' (mul_pos hρ hτ')) ≤
        scorePotential X P β (ρ * τ) l hM0) ∨
    ((∀ i, rowScore X P 0 (ρ * τ_next) (regMat_posDef_cutBox D T_ext y E G hAG hBd le_rfl (mul_pos hρ hτn)) i ≤ 2 * l) ∧
      scorePotential X P 0 (ρ * τ_next) l (regMat_posDef_cutBox D T_ext y E G hAG hBd le_rfl (mul_pos hρ hτn)) ≤
        scorePotential X P β (ρ * τ) l hM0) := by
  intro R_Q B_Q X P l hBd hM0
  have hl_nn : 0 ≤ l := Real.rpow_nonneg D.inp.ht_pos.le _
  have hτ_pos : 0 < τ := hτn.trans_le hτ_le
  have hmem_ext : ∀ x : {w // w ∈ R_Q}, (∃ b ∈ D.inp.B, (torusL1Dist L x.1.1 b : ℝ) ≤ (1 / 2 : ℝ) * D.inp.t ^ (-4 : ℝ)) →
      x.1.1 ∈ D.extCoords ∧ x.1.1 ∉ T_ext := fun x ⟨b, hbB, hdist⟩ => by
    have hxR := (Finset.mem_filter.mp x.2).2
    have hxA0 : x.1.1 ∈ D.inp.A0 := (Finset.mem_sdiff.mp hxR).1
    have hxnotB : x.1.1 ∉ D.inp.B := fun h => (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_left _ h)
    have hxnotT : x.1.1 ∉ T_ext := fun h => (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_right _ h)
    have hxK : x.1.1 ∈ heatNearSet D.inp := Finset.mem_filter.mpr ⟨hxA0, b, hbB, by linarith [Real.rpow_pos_of_pos D.inp.ht_pos (-4 : ℝ)]⟩
    exact ⟨Finset.mem_sdiff.mpr ⟨hxK, hxnotB⟩, hxnotT⟩
  let β1 : ℝ → ℝ := fun s => (1 - s) * β
  have hβ1_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ β1 s := fun s hs => mul_nonneg (by linarith [hs.2]) hβ
  have hM1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, (regMat X P (β1 s) (ρ * τ)).PosDef := fun s hs =>
    regMat_posDef_cutBox D T_ext y E G hAG hBd (hβ1_nn s hs) (mul_pos hρ hτ_pos)
  let f1 : {w // w ∈ R_Q} → ℝ → ℝ := fun i s => ((X * (regMat X P (β1 s) (ρ * τ))⁻¹ * Xᴴ) i i).re
  have hf1_eq : ∀ i, ∀ s (hs : s ∈ Set.Icc (0 : ℝ) 1), f1 i s = rowScore X P (β1 s) (ρ * τ) (hM1 s hs) i := fun i s hs =>
    (rowScore_eq_inv_diag_re X P (hβ1_nn s hs) (mul_pos hρ hτ_pos).le (hM1 s hs) i).symm
  have hf1_cont : ∀ i, ContinuousOn (f1 i) (Set.Icc 0 1) := fun i =>
    rowScore_continuousOn_curve X P (Set.Icc 0 1) β1 (fun _ => ρ * τ)
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const) continuousOn_const hM1 i
  have hf1_0 : ∀ i, f1 i 0 ≤ 2 * l := fun i => by
    rw [hf1_eq i 0 ⟨le_rfl, zero_le_one⟩]; simpa [β1] using hinit i
  rcases continuous_monotone_first_crossing f1 (2 * l) hf1_cont hf1_0 with hno1 | ⟨sStar, hsIcc, hall1, xStar, hxStar⟩
  · let τ2 : ℝ → ℝ := fun s => (1 - s) * τ + s * τ_next
    have hτ2_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < τ2 s := fun s hs => by
      dsimp only [τ2]; have : (1 - s) * τ_next + s * τ_next ≤ (1 - s) * τ + s * τ_next := by nlinarith [hs.1, hs.2]
      linarith
    have hM2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, (regMat X P 0 (ρ * τ2 s)).PosDef := fun s hs =>
      regMat_posDef_cutBox D T_ext y E G hAG hBd le_rfl (mul_pos hρ (hτ2_pos s hs))
    let f2 : {w // w ∈ R_Q} → ℝ → ℝ := fun i s => ((X * (regMat X P 0 (ρ * τ2 s))⁻¹ * Xᴴ) i i).re
    have hf2_eq : ∀ i, ∀ s (hs : s ∈ Set.Icc (0 : ℝ) 1), f2 i s = rowScore X P 0 (ρ * τ2 s) (hM2 s hs) i := fun i s hs =>
      (rowScore_eq_inv_diag_re X P le_rfl (mul_pos hρ (hτ2_pos s hs)).le (hM2 s hs) i).symm
    have hf2_cont : ∀ i, ContinuousOn (f2 i) (Set.Icc 0 1) := fun i =>
      rowScore_continuousOn_curve X P (Set.Icc 0 1) (fun _ => 0) (fun s => ρ * τ2 s) continuousOn_const
        (continuousOn_const.mul (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add (continuousOn_id.mul continuousOn_const)))
        hM2 i
    have hf2_0 : ∀ i, f2 i 0 ≤ 2 * l := fun i => by
      have hi1 := (hno1 i).le; rw [hf1_eq i 1 ⟨zero_le_one, le_rfl⟩] at hi1
      rw [hf2_eq i 0 ⟨le_rfl, zero_le_one⟩]; simpa [β1, τ2] using hi1
    rcases continuous_monotone_first_crossing f2 (2 * l) hf2_cont hf2_0 with hno2 | ⟨sStar, hsIcc, hall2, xStar, hxStar⟩
    · have hall_end : ∀ i, rowScore X P 0 (ρ * τ_next) (regMat_posDef_cutBox D T_ext y E G hAG hBd le_rfl (mul_pos hρ hτn)) i ≤ 2 * l := fun i => by
        have hi := (hno2 i).le; rw [hf2_eq i 1 ⟨zero_le_one, le_rfl⟩] at hi; simpa [τ2] using hi
      exact Or.inr ⟨hall_end, (scorePotential_basic_props _ _ (r_star := 0) hl_nn).2.2 fun i =>
        ⟨(rowScore_basic_bounds X P hβ (mul_pos hρ hτ_pos).le hM0).1 i,
          rowScore_antitone_params X P hβ (mul_le_mul_of_nonneg_left hτ_le hρ.le) _ hM0 i, by linarith [hall_end i]⟩⟩
    · have hτ'_pos : 0 < τ2 sStar := hτ2_pos sStar hsIcc
      have hall' : ∀ i, rowScore X P 0 (ρ * τ2 sStar) (regMat_posDef_cutBox D T_ext y E G hAG hBd le_rfl (mul_pos hρ hτ'_pos)) i ≤ 2 * l := fun i => by
        rw [← hf2_eq i sStar hsIcc]; exact hall2 i
      have hx' : rowScore X P 0 (ρ * τ2 sStar) (regMat_posDef_cutBox D T_ext y E G hAG hBd le_rfl (mul_pos hρ hτ'_pos)) xStar = 2 * l := by
        rw [← hf2_eq xStar sStar hsIcc]; exact hxStar
      have hnear := hloc xStar le_rfl (mul_pos hρ hτ'_pos).le _ hx'.ge
      obtain ⟨hxext, hxnotT⟩ := hmem_ext xStar hnear
      refine Or.inl ⟨0, τ2 sStar, le_rfl, hτ'_pos, xStar, hβ, by dsimp only [τ2]; nlinarith [hsIcc.1, hsIcc.2], by dsimp only [τ2]; nlinarith [hsIcc.1, hsIcc.2],
        hxext, hxnotT, hnear, hall', hx', (scorePotential_basic_props _ _ (r_star := 0) hl_nn).2.2 fun i =>
          ⟨(rowScore_basic_bounds X P hβ (mul_pos hρ hτ_pos).le hM0).1 i,
            rowScore_antitone_params X P hβ (mul_le_mul_of_nonneg_left (by dsimp only [τ2]; nlinarith [hsIcc.1, hsIcc.2]) hρ.le) _ hM0 i,
            by linarith [hall' i]⟩⟩
  · have hβ'_nn : 0 ≤ β1 sStar := hβ1_nn sStar hsIcc
    have hall' : ∀ i, rowScore X P (β1 sStar) (ρ * τ) (regMat_posDef_cutBox D T_ext y E G hAG hBd hβ'_nn (mul_pos hρ hτ_pos)) i ≤ 2 * l := fun i => by
      rw [← hf1_eq i sStar hsIcc]; exact hall1 i
    have hx' : rowScore X P (β1 sStar) (ρ * τ) (regMat_posDef_cutBox D T_ext y E G hAG hBd hβ'_nn (mul_pos hρ hτ_pos)) xStar = 2 * l := by
      rw [← hf1_eq xStar sStar hsIcc]; exact hxStar
    have hnear := hloc xStar hβ'_nn (mul_pos hρ hτ_pos).le _ hx'.ge
    obtain ⟨hxext, hxnotT⟩ := hmem_ext xStar hnear
    refine Or.inl ⟨β1 sStar, τ, hβ'_nn, hτ_pos, xStar, by dsimp only [β1]; nlinarith [hsIcc.1, hsIcc.2], hτ_le, le_rfl,
      hxext, hxnotT, hnear, hall', hx', (scorePotential_basic_props _ _ (r_star := 0) hl_nn).2.2 fun i =>
        ⟨(rowScore_basic_bounds X P hβ (mul_pos hρ hτ_pos).le hM0).1 i,
          rowScore_antitone_params X P (by dsimp only [β1]; nlinarith [hsIcc.1, hsIcc.2]) le_rfl _ hM0 i,
          by linarith [hall' i]⟩⟩

/-! ### 2C. Uniform Constants, Clock Thresholds, Far-Entry Decay & Single-Step Score/Lyapunov Package -/

/-- Uniform moment/channel constants determined explicitly by `(c_D, C_in, A_bound)`. -/
def heCpt (C_in : ℝ) : ℝ := 2 * (2 + C_in)
def heC1 (C_in : ℝ) : ℝ := 4 * max C_in (2 + 8 * C_in ^ 2)
def heC2 (C_in : ℝ) : ℝ := 4 * max (1 + 8 * C_in + 4 * C_in ^ 2) (6 * (2 + 2 * C_in) * (2 + 8 * C_in ^ 2))
def heC4 (C_in A_bound : ℝ) : ℝ := (heCpt C_in) ^ 2 * (4 + heC2 C_in * (1 + 4 * A_bound + C_in))
def heCc2 (C_in A_bound : ℝ) : ℝ := 4 + heC2 C_in * (1 + 4 * A_bound + C_in)
def heCw (c_D A_bound : ℝ) : ℝ := Real.sqrt (2 * A_bound / c_D) + 1
def heCj (c_D C_in A_bound : ℝ) : ℝ := 8 * (2 * A_bound) ^ 2 * heCpt C_in * max (heCw c_D A_bound) (2 * A_bound)
def heCv2 (c_D C_in A_bound : ℝ) : ℝ := heCc2 C_in A_bound * (max (heCw c_D A_bound) (2 * A_bound)) ^ 2 * ((2 * A_bound) ^ 2 + 1)
def heCvp (C_in A_bound : ℝ) : ℝ := 4 * heCc2 C_in A_bound * ((2 * A_bound) ^ 4 + 1)
def heCb (c_D : ℝ) : ℝ := (Real.sqrt 3 + 1) / (2 * c_D)
def heCD0 (c_D C_in A_bound : ℝ) : ℝ :=
  8 * ((heCpt C_in) ^ 2 * (2 * A_bound / c_D) + 1) + 16 * heCpt C_in * heCb c_D
def heCD1 (c_D C_in A_bound : ℝ) : ℝ :=
  8 * ((heC2 C_in * (2 * A_bound / c_D) + 4 * (2 / c_D + C_in ^ 2 + 4 * A_bound ^ 2 + 4 * C_in * A_bound ^ 2 / c_D)) + 1) +
    16 * heC1 C_in * heCb c_D
def heCD2 (c_D C_in A_bound : ℝ) : ℝ :=
  256 * (heC4 C_in A_bound * (2 * A_bound / c_D) ^ 2 + 1) + 64 * (heCb c_D) ^ 2 * heCc2 C_in A_bound
def heCsj (c_D C_in A_bound : ℝ) : ℝ :=
  16 * (Real.sqrt (C_in / c_D) + 1) * (2 * A_bound * heCpt C_in + 1) + 64 * heCD0 c_D C_in A_bound + 8
def heCsv (c_D C_in A_bound : ℝ) : ℝ :=
  (1024 * (C_in / c_D) ^ 2 * (heCc2 C_in A_bound + heC4 C_in A_bound * (4 * A_bound ^ 2) + 1) +
    256 * heCD2 c_D C_in A_bound + 16) * ((2 * A_bound) ^ 2 + 2)
def heClin (c_D C_in A_bound : ℝ) : ℝ :=
  32 * (heC1 C_in * (Real.sqrt (C_in / c_D) * (2 * A_bound) + 1) + heCD1 c_D C_in A_bound + 1)

lemma heConsts_pos {c_D C_in A_bound : ℝ} (hcD : 0 < c_D) (hCin : 1 ≤ C_in) (hA : 1 ≤ A_bound) :
    0 < heCpt C_in ∧ 0 < heC1 C_in ∧ 0 < heC2 C_in ∧ 0 < heC4 C_in A_bound ∧ 0 < heCc2 C_in A_bound ∧
    0 < heCw c_D A_bound ∧ 0 < heCj c_D C_in A_bound ∧ 0 < heCv2 c_D C_in A_bound ∧ 0 < heCvp C_in A_bound ∧
    0 < heCD0 c_D C_in A_bound ∧ 0 < heCD1 c_D C_in A_bound ∧ 0 < heCD2 c_D C_in A_bound ∧
    0 < heCsj c_D C_in A_bound ∧ 0 < heCsv c_D C_in A_bound ∧ 0 < heClin c_D C_in A_bound := by
  have hCpt : 0 < heCpt C_in := by unfold heCpt; positivity
  have hC1 : 0 < heC1 C_in := by unfold heC1; exact mul_pos (by norm_num) (lt_of_lt_of_le (by linarith) (le_max_left _ _))
  have hC2 : 0 < heC2 C_in := by unfold heC2; exact mul_pos (by norm_num) (lt_of_lt_of_le (by positivity) (le_max_left _ _))
  have hC4 : 0 < heC4 C_in A_bound := by unfold heC4; positivity
  have hCc2 : 0 < heCc2 C_in A_bound := by unfold heCc2; positivity
  have hCw : 0 < heCw c_D A_bound := by unfold heCw; positivity
  have hCb : 0 < heCb c_D := by unfold heCb; positivity
  have hCj : 0 < heCj c_D C_in A_bound := by unfold heCj; exact mul_pos (by positivity) (lt_of_lt_of_le hCw (le_max_left _ _))
  have hCv2 : 0 < heCv2 c_D C_in A_bound := by unfold heCv2; exact mul_pos (mul_pos hCc2 (sq_pos_of_pos (lt_of_lt_of_le hCw (le_max_left _ _)))) (by positivity)
  have hCvp : 0 < heCvp C_in A_bound := by unfold heCvp; positivity
  have hCD0 : 0 < heCD0 c_D C_in A_bound := by unfold heCD0; positivity
  have hCD1 : 0 < heCD1 c_D C_in A_bound := by unfold heCD1; positivity
  have hCD2 : 0 < heCD2 c_D C_in A_bound := by unfold heCD2; positivity
  have hCsj : 0 < heCsj c_D C_in A_bound := by unfold heCsj; positivity
  have hCsv : 0 < heCsv c_D C_in A_bound := by unfold heCsv; positivity
  have hClin : 0 < heClin c_D C_in A_bound := by unfold heClin; positivity
  exact ⟨hCpt, hC1, hC2, hC4, hCc2, hCw, hCj, hCv2, hCvp, hCD0, hCD1, hCD2, hCsj, hCsv, hClin⟩

/-- Unified small-disorder and small-clock predicate for concrete adaptive heat execution. -/
def HeatExecClockOK (c_D C_in C_met A_bound : ℝ) (B0 : ℕ) (lam t : ℝ) : Prop :=
  HeatAprioriClockOK c_D C_in C_met t ∧
  lam ≤ min (1 / 2) (1 / (64 * C_in * (4 * A_bound + C_in + 2))) ∧
  t ≤ min (1 / 4) (1 / (32 * C_in ^ 2 * (4 * A_bound + C_in + 2))) ∧
  -- Far-entry Combes–Thomas decay (`‖G i c‖ ≤ t^{500}`)
  (C_met + 2) * t ^ (-(103 / 100 : ℝ)) ≤ (1 / 4 : ℝ) * t ^ (-4 : ℝ) ∧
  c_D * t ≤ 24 ∧
  2 * (c_D * t)⁻¹ * Real.exp (-(c_D / 96) * t ^ (-3 : ℝ)) ≤ t ^ (500 : ℕ) ∧
  -- Single-step D0/Z/Y/score/Lyapunov smallness
  heCD0 c_D C_in A_bound * t ^ ePar ≤ 1 / 4 ∧
  (2 * Real.sqrt (2 * A_bound / c_D) * heCpt C_in + 1) * t ^ (ePar / 2) ≤ 1 ∧
  (heCpt C_in / c_D + 1) * t ^ (250 : ℕ) ≤ 1 / 8 ∧
  (64 * (heCD1 c_D C_in A_bound + heCD2 c_D C_in A_bound + heCc2 C_in A_bound * (C_in / c_D) * (2 * A_bound) ^ 2 +
    heC4 C_in A_bound * (C_in / c_D) ^ 2 * (2 * A_bound) ^ 4 + heCpt C_in * Real.sqrt (C_in / c_D) * heCD0 c_D C_in A_bound + 1)) *
    t ^ (1 / 10000 : ℝ) ≤ 1 / 8 ∧
  -- Smallness of `lam` for nearby-reversal passive bounds `(P1)/(P2)/(P4)`
  ((2 * B0 + 4 : ℕ) : ℝ) * (heCj c_D C_in A_bound + heCsj c_D C_in A_bound + 16 * A_bound ^ 2 * heCpt C_in + 1) * lam ≤
    min (A_bound / 16) (1 / 32) ∧
  -- Smallness of `t` for Channel 1-7 / `hcover` / Section 3 exponent absorptions
  ((2 * B0 + 4 : ℕ) : ℝ) * (heCj c_D C_in A_bound + heCsj c_D C_in A_bound + heClin c_D C_in A_bound +
    heC1 C_in + heC2 C_in + heCpt C_in + heCw c_D A_bound + 16 * A_bound ^ 2 + C_in / c_D + 1) ^ 4 *
    t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 / 64 ∧
  1000 * t ^ (-(4 / 1000 : ℝ) - 3 * uPar) ≤ t ^ (-(5 / 1000 : ℝ))

/-- Existence of uniform `(lam_star, t_star)` ensuring `HeatExecClockOK`. -/
theorem exists_heatExec_thresh {c_D C_in C_met A_bound : ℝ} (B0 : ℕ)
    (hcD : 0 < c_D) (hCin : 1 ≤ C_in) (hCmet : 0 ≤ C_met) (hA : 1 ≤ A_bound) :
    ∃ lam_star t_star : ℝ, 0 < lam_star ∧ 0 < t_star ∧ t_star ≤ 1 / 4 ∧
      ∀ lam t : ℝ, 0 < lam → lam ≤ lam_star → 0 < t → t ≤ t_star →
        HeatExecClockOK c_D C_in C_met A_bound B0 lam t := by
  obtain ⟨hCpt, hC1, hC2, hC4, hCc2, hCw, hCj, _, _, hCD0, hCD1, hCD2, hCsj, _, hClin⟩ :=
    heConsts_pos hcD hCin hA
  obtain ⟨t_ap, htap_pos, htap_q, htap_ok⟩ := exists_heatApriori_thresh hcD hCin hCmet
  let lam1 : ℝ := min (1 / 2) (1 / (64 * C_in * (4 * A_bound + C_in + 2)))
  let K_lam : ℝ := ((2 * B0 + 4 : ℕ) : ℝ) * (heCj c_D C_in A_bound + heCsj c_D C_in A_bound + 16 * A_bound ^ 2 * heCpt C_in + 1)
  have hKlam_pos : 0 < K_lam := by dsimp only [K_lam]; positivity
  let lam_star : ℝ := min lam1 (min (A_bound / 16) (1 / 32) / K_lam)
  have hlam_pos : 0 < lam_star := lt_min (lt_min (by norm_num) (by positivity)) (div_pos (lt_min (by positivity) (by norm_num)) hKlam_pos)
  let t_den : ℝ := min (1 / 4) (1 / (32 * C_in ^ 2 * (4 * A_bound + C_in + 2)))
  have htden_pos : 0 < t_den := lt_min (by norm_num) (by positivity)
  obtain ⟨t_ct, htct_pos, _, htct_bd⟩ := exists_threshold_poly_stretched_exp
    (C_poly := max 1 (2 / c_D)) (M := 501) (c := c_D / 96) (c' := 0) (γ_lo := 1) (γ_hi := 3)
    (le_max_left _ _) (by norm_num) (by positivity) le_rfl zero_lt_one (by norm_num)
  let K_big : ℝ := max (max (4 * (C_met + 2)) (c_D / 24 + 1))
    (max (max (4 * heCD0 c_D C_in A_bound) (2 * Real.sqrt (2 * A_bound / c_D) * heCpt C_in + 1))
      (max (max (8 * (heCpt C_in / c_D + 1)) (512 * (heCD1 c_D C_in A_bound + heCD2 c_D C_in A_bound +
        heCc2 C_in A_bound * (C_in / c_D) * (2 * A_bound) ^ 2 + heC4 C_in A_bound * (C_in / c_D) ^ 2 * (2 * A_bound) ^ 4 +
        heCpt C_in * Real.sqrt (C_in / c_D) * heCD0 c_D C_in A_bound + 1)))
      (max (64 * ((2 * B0 + 4 : ℕ) : ℝ) * (heCj c_D C_in A_bound + heCsj c_D C_in A_bound + heClin c_D C_in A_bound +
        heC1 C_in + heC2 C_in + heCpt C_in + heCw c_D A_bound + 16 * A_bound ^ 2 + C_in / c_D + 1) ^ 4) 1000)))
  have hKbig_ge1 : 1 ≤ K_big := by
    have : (1 : ℝ) ≤ c_D / 24 + 1 := by linarith [div_pos hcD (by norm_num : (0 : ℝ) < 24)]
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hKbig_pos : 0 < K_big := lt_of_lt_of_le zero_lt_one hKbig_ge1
  let t_pw : ℝ := (1 / K_big) ^ ((10 : ℝ) ^ 26)
  have htpw_pos : 0 < t_pw := Real.rpow_pos_of_pos (div_pos zero_lt_one hKbig_pos) _
  let t_star : ℝ := min t_ap (min t_den (min t_ct t_pw))
  refine ⟨lam_star, t_star, hlam_pos, lt_min htap_pos (lt_min htden_pos (lt_min htct_pos htpw_pos)),
    (min_le_left _ _).trans htap_q, fun lam t hlam0 hlam_le ht0 ht_le => ?_⟩
  have htap := ht_le.trans (min_le_left _ _)
  have htden := ht_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htct := ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htpw := ht_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ht1 : t ≤ 1 := (htap.trans htap_q).trans (by norm_num)
  have hK_rpow : ∀ α : ℝ, (1 / (10 : ℝ) ^ 26) ≤ α → K_big * t ^ α ≤ 1 := fun α hα => by
    have h1 : t ^ α ≤ t ^ (1 / (10 : ℝ) ^ 26) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hα
    have h2 : t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 / K_big := by
      have hr := Real.rpow_le_rpow ht0.le htpw (by positivity : 0 ≤ 1 / (10 : ℝ) ^ 26)
      dsimp only [t_pw] at hr
      rwa [← Real.rpow_mul (by positivity : 0 ≤ 1 / K_big), mul_one_div_cancel (by positivity : (10 : ℝ) ^ 26 ≠ 0), Real.rpow_one] at hr
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hKbig_pos.le
    rwa [mul_one_div_cancel hKbig_pos.ne'] at h3
  have hK1 : K_big * t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 := hK_rpow _ le_rfl
  have hKb_t : K_big * t ≤ 1 := by simpa [Real.rpow_one] using hK_rpow 1 (by norm_num)
  have hmet : (C_met + 2) * t ^ (-(103 / 100 : ℝ)) ≤ (1 / 4 : ℝ) * t ^ (-4 : ℝ) := by
    have hsub : 4 * (C_met + 2) ≤ K_big := (le_max_left _ _).trans (le_max_left _ _)
    have hpow : t ^ (297 / 100 : ℝ) ≤ t := by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by norm_num : (1 : ℝ) ≤ 297 / 100)
    have hcoef : 4 * (C_met + 2) * t ^ (297 / 100 : ℝ) ≤ 1 :=
      (mul_le_mul hsub hpow (Real.rpow_nonneg ht0.le _) hKbig_pos.le).trans hKb_t
    have hrel : t ^ (-(103 / 100 : ℝ)) = t ^ (297 / 100 : ℝ) * t ^ (-4 : ℝ) := by rw [← Real.rpow_add ht0]; congr 1; norm_num
    rw [hrel]; have hm := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg ht0.le (-4 : ℝ)); linarith
  have hcD24 : c_D * t ≤ 24 := by
    have hsub : c_D / 24 ≤ K_big := (by linarith : c_D / 24 ≤ c_D / 24 + 1).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hm := (mul_le_mul_of_nonneg_right hsub ht0.le).trans hKb_t; linarith
  have hct : 2 * (c_D * t)⁻¹ * Real.exp (-(c_D / 96) * t ^ (-3 : ℝ)) ≤ t ^ (500 : ℕ) := by
    have hsm0 := htct_bd t ht0 htct; simp only [zero_mul, neg_zero, Real.exp_zero] at hsm0
    have hsm : (2 / c_D) * t ^ (-501 : ℝ) * Real.exp (-(c_D / 96) * t ^ (-3 : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 (2 / c_D)) (Real.rpow_nonneg ht0.le _)) (Real.exp_pos _).le).trans hsm0
    have h500 : t ^ (500 : ℕ) = t ^ (500 : ℝ) := (Real.rpow_natCast t 500).symm
    have hrel : 2 * (c_D * t)⁻¹ * Real.exp (-(c_D / 96) * t ^ (-3 : ℝ)) =
        (2 / c_D * t ^ (-501 : ℝ) * Real.exp (-(c_D / 96) * t ^ (-3 : ℝ))) * t ^ (500 : ℝ) := by
      have hr : t ^ (-501 : ℝ) * t ^ (500 : ℝ) = t⁻¹ := by
        rw [← Real.rpow_add ht0, show (-501 : ℝ) + 500 = -1 by norm_num, Real.rpow_neg_one]
      calc 2 * (c_D * t)⁻¹ * Real.exp (-(c_D / 96) * t ^ (-3 : ℝ))
          = 2 / c_D * t⁻¹ * Real.exp (-(c_D / 96) * t ^ (-3 : ℝ)) := by field_simp [hcD.ne', ht0.ne']
        _ = 2 / c_D * (t ^ (-501 : ℝ) * t ^ (500 : ℝ)) * Real.exp (-(c_D / 96) * t ^ (-3 : ℝ)) := by rw [hr]
        _ = (2 / c_D * t ^ (-501 : ℝ) * Real.exp (-(c_D / 96) * t ^ (-3 : ℝ))) * t ^ (500 : ℝ) := by ring
    rw [h500, hrel]; exact (mul_le_mul_of_nonneg_right hsm (Real.rpow_nonneg ht0.le _)).trans_eq (one_mul _)
  have hCD0_bd : heCD0 c_D C_in A_bound * t ^ ePar ≤ 1 / 4 := by
    have hsub : 4 * heCD0 c_D C_in A_bound ≤ K_big := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hm := (mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg ht0.le _)).trans (hK_rpow ePar (by unfold ePar; norm_num)); linarith
  have hY_bd : (2 * Real.sqrt (2 * A_bound / c_D) * heCpt C_in + 1) * t ^ (ePar / 2) ≤ 1 := by
    have hsub : 2 * Real.sqrt (2 * A_bound / c_D) * heCpt C_in + 1 ≤ K_big := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg ht0.le _)).trans (hK_rpow (ePar / 2) (by unfold ePar; norm_num))
  have hZ_bd : (heCpt C_in / c_D + 1) * t ^ (250 : ℕ) ≤ 1 / 8 := by
    have hsub : 8 * (heCpt C_in / c_D + 1) ≤ K_big := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have h250 : t ^ (250 : ℕ) ≤ t := by simpa using pow_le_pow_of_le_one ht0.le ht1 (by omega : 1 ≤ 250)
    have hm := (mul_le_mul hsub h250 (pow_nonneg ht0.le _) hKbig_pos.le).trans hKb_t; linarith
  have hlyap_bd : (64 * (heCD1 c_D C_in A_bound + heCD2 c_D C_in A_bound + heCc2 C_in A_bound * (C_in / c_D) * (2 * A_bound) ^ 2 +
      heC4 C_in A_bound * (C_in / c_D) ^ 2 * (2 * A_bound) ^ 4 + heCpt C_in * Real.sqrt (C_in / c_D) * heCD0 c_D C_in A_bound + 1)) *
      t ^ (1 / 10000 : ℝ) ≤ 1 / 8 := by
    have hsub : 512 * (heCD1 c_D C_in A_bound + heCD2 c_D C_in A_bound + heCc2 C_in A_bound * (C_in / c_D) * (2 * A_bound) ^ 2 +
        heC4 C_in A_bound * (C_in / c_D) ^ 2 * (2 * A_bound) ^ 4 + heCpt C_in * Real.sqrt (C_in / c_D) * heCD0 c_D C_in A_bound + 1) ≤ K_big :=
      (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hm := (mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg ht0.le _)).trans (hK_rpow (1 / 10000) (by norm_num)); linarith
  have hlam_near : K_lam * lam ≤ min (A_bound / 16) (1 / 32) := by
    have h1 := (le_div_iff₀ hKlam_pos).mp (hlam_le.trans (min_le_right _ _)); linarith
  have ht_tiny : ((2 * B0 + 4 : ℕ) : ℝ) * (heCj c_D C_in A_bound + heCsj c_D C_in A_bound + heClin c_D C_in A_bound +
      heC1 C_in + heC2 C_in + heCpt C_in + heCw c_D A_bound + 16 * A_bound ^ 2 + C_in / c_D + 1) ^ 4 *
      t ^ (1 / (10 : ℝ) ^ 26) ≤ 1 / 64 := by
    have hsub : 64 * ((2 * B0 + 4 : ℕ) : ℝ) * (heCj c_D C_in A_bound + heCsj c_D C_in A_bound + heClin c_D C_in A_bound +
        heC1 C_in + heC2 C_in + heCpt C_in + heCw c_D A_bound + 16 * A_bound ^ 2 + C_in / c_D + 1) ^ 4 ≤ K_big :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hm := (mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg ht0.le _)).trans hK1; linarith
  have hext_cnt : 1000 * t ^ (-(4 / 1000 : ℝ) - 3 * uPar) ≤ t ^ (-(5 / 1000 : ℝ)) := by
    have hsub : (1000 : ℝ) ≤ K_big := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hcoef := (mul_le_mul_of_nonneg_right hsub (Real.rpow_nonneg ht0.le _)).trans
      (hK_rpow (1 / 1000 - 3 * uPar) (by unfold uPar; norm_num))
    have hrel : t ^ (-(4 / 1000 : ℝ) - 3 * uPar) = t ^ (1 / 1000 - 3 * uPar) * t ^ (-(5 / 1000 : ℝ)) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    rw [hrel, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg ht0.le _)).trans_eq (one_mul _)
  exact ⟨htap_ok t ht0 htap, hlam_le.trans (min_le_left _ _), htden, hmet, hcD24, hct, hCD0_bd, hY_bd, hZ_bd, hlyap_bd, hlam_near, ht_tiny, hext_cnt⟩

/-- **Far-Entry Cut-Box Combes–Thomas Decay**:
for any active exterior site `i ∈ A₀ \ K` (`d(i, B) > 2 t^{-4}`) and any active site `c ∈ K`
within `t^{-4}` of `B`, `‖G i c‖ ≤ t^{500}` (super-exponentially small in `t`). -/
theorem cutBox_far_entry_decay {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (ht_ok : HeatExecClockOK D.c_D D.C_in D.C_met D.inp.A_bound D.inp.B0 D.inp.lam D.inp.t)
    (T_ext : Finset (Torus3D L)) (hT_sub : T_ext ⊆ D.extCoords)
    (hT_card : (T_ext.card : ℝ) ≤ D.inp.t ^ (-(1 + ehPar)))
    (y : Torus3D L → ℂ) (E : ℝ) (G : Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ)
    (hreal : ∀ w ∈ D.inp.Q, w ∉ D.inp.A0 \ T_ext → (y w).im = 0)
    (hdamp : ∀ w ∈ D.inp.A0 \ T_ext, D.c_D * D.inp.t ≤ -(y w).im)
    (hAG : cutSchrodingerMat L D.inp.Q y E * G = 1) (hGA : G * cutSchrodingerMat L D.inp.Q y E = 1)
    {i c : {w // w ∈ D.inp.Q}} (hiA : i.1 ∈ D.inp.A0 \ T_ext) (hiFar : i.1 ∉ heatNearSet D.inp)
    (hcA : c.1 ∈ D.inp.A0 \ T_ext) (hcNear : ∃ b ∈ D.inp.B, (torusL1Dist L c.1 b : ℝ) ≤ D.inp.t ^ (-4 : ℝ)) :
    ‖G i c‖ ≤ D.inp.t ^ (500 : ℕ) := by
  have ht0 := D.inp.ht_pos; have ht1 : D.inp.t ≤ 1 := ht_ok.1.1.trans (by norm_num)
  let A := D.inp.A0 \ T_ext; let A_Q := qFilter D.inp.Q A
  have hD_nn : ∀ w : {a // a ∈ D.inp.Q}, 0 ≤ cutBoxD D.inp.Q y w := fun w => by
    unfold cutBoxD; by_cases hw : w.1 ∈ A
    · exact le_trans (mul_nonneg D.hcD_pos.le ht0.le) (hdamp w.1 hw)
    · rw [hreal w.1 w.2 hw, neg_zero]
  have hD_supp : ∀ w ∉ A_Q, cutBoxD D.inp.Q y w = 0 := fun w hw => by
    simp [cutBoxD, hreal w.1 w.2 (by simpa [A_Q, qFilter, A] using hw)]
  have hH_row : ∀ x : {a // a ∈ D.inp.Q}, ∑ z : {a // a ∈ D.inp.Q}, (if x ≠ z then |cutBoxH0 D.inp.Q y x z| else 0) ≤ (6 : ℝ) * 1 := fun x => by
    have hle : ∑ z : {a // a ∈ D.inp.Q}, (if x ≠ z then |cutBoxH0 D.inp.Q y x z| else 0) ≤
        ∑ z : Torus3D L, if torusAdj L x.1 z then (1 : ℝ) else 0 := by
      refine (Finset.sum_le_sum fun z _ => ?_).trans ((Finset.sum_coe_sort D.inp.Q (fun z => if torusAdj L x.1 z then (1 : ℝ) else 0)).le.trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D.inp.Q) fun _ _ _ => by split_ifs <;> norm_num))
      by_cases hxz : x = z
      · simp only [hxz, ne_eq, not_true_eq_false, ↓reduceIte]; split_ifs <;> norm_num
      · simp only [hxz, ne_eq, not_false_eq_true, ↓reduceIte, cutBoxH0, zero_sub, abs_neg]; split_ifs <;> norm_num
    have hcard6 : (∑ z : Torus3D L, if torusAdj L x.1 z then (1 : ℝ) else 0) = 6 := by
      rw [← Finset.sum_filter]
      have hbij : ∑ _z ∈ Finset.univ.filter (fun z => torusAdj L x.1 z), (1 : ℝ) = ∑ _k : Fin 6, (1 : ℝ) := by
        symm; refine Finset.sum_bij (fun k _ => torusStep L x.1 k)
          (fun k _ => by simp [torusAdj_iff_exists_step D.hL3]) (fun _ _ _ _ h => torusStep_injective D.hL3 x.1 h)
          (fun z hz => by obtain ⟨k, rfl⟩ := (torusAdj_iff_exists_step D.hL3 x.1 z).mp (Finset.mem_filter.mp hz).2; exact ⟨k, Finset.mem_univ k, rfl⟩)
          (fun _ _ => rfl)
      rw [hbij]; simp
    linarith
  let η : ℝ := (D.c_D / 24) * D.inp.t
  have hη0 : 0 ≤ η := by dsimp only [η]; have := D.hcD_pos; positivity
  have hη1 : η ≤ 1 := by dsimp only [η]; linarith [ht_ok.2.2.2.2.1]
  have hsm : (6 : ℝ) * (2 * 1 * η) * (D.c_D * D.inp.t)⁻¹ ≤ 1 / 2 := by
    dsimp only [η]; have : (6 : ℝ) * (2 * 1 * (D.c_D / 24 * D.inp.t)) * (D.c_D * D.inp.t)⁻¹ = 1 / 2 := by
      field_simp [D.hcD_pos.ne', ht0.ne']; ring
    linarith
  let φ : {w // w ∈ D.inp.Q} → ℝ := fun w => η * collapsedDist L (D.inp.Q \ A) c.1 w.1
  rw [cutSchrodingerMat_eq_shiftedDissipativeOp] at hAG hGA
  have hct := (combes_thomas_active_decay (cutBoxH0 D.inp.Q y) (cutBoxH0_transpose D.inp.Q y) (cutBoxD D.inp.Q y) hD_nn
    A_Q hD_supp E G hAG hGA D.hcD_pos ht0 zero_le_one hη0 hη1 (fun x hx => hdamp x.1 (by simpa [A_Q, qFilter, A] using hx))
    hH_row φ (fun u v hnot hne => by
      by_cases huv : u = v; · rw [huv]
      · have hadj : torusAdj L u.1 v.1 := by by_contra hn; exact hne (by simp [cutBoxH0, huv, hn])
        have hT : u.1 ∈ D.inp.Q \ A ∨ v.1 ∈ D.inp.Q \ A :=
          hnot.imp (fun hu => Finset.mem_sdiff.mpr ⟨u.2, by simpa [A_Q, qFilter, A] using hu⟩)
            (fun hv => Finset.mem_sdiff.mpr ⟨v.2, by simpa [A_Q, qFilter, A] using hv⟩)
        have h0 := collapsedDist_eq_zero_of_adj_terminal (D.inp.Q \ A) hadj hT
        have h0' : collapsedDist L (D.inp.Q \ A) v.1 u.1 = 0 := by rwa [collapsedDist_comm D.hL3]
        have hsame : collapsedDist L (D.inp.Q \ A) c.1 u.1 = collapsedDist L (D.inp.Q \ A) c.1 v.1 :=
          le_antisymm (by linarith [collapsedDist_triangle D.hL3 (D.inp.Q \ A) c.1 v.1 u.1])
            (by linarith [collapsedDist_triangle D.hL3 (D.inp.Q \ A) c.1 u.1 v.1])
        simp [φ, hsame])
    (fun u v hne => by
      by_cases huv : u = v; · simp [huv, hη0]
      · have hadj : torusAdj L u.1 v.1 := by by_contra hn; exact hne (by simp [cutBoxH0, huv, hn])
        have hlip := abs_collapsedDist_sub_le_of_adj D.hL3 (D.inp.Q \ A) c.1 hadj
        dsimp only [φ]; rw [← mul_sub, abs_mul, abs_of_nonneg hη0]
        exact (mul_le_mul_of_nonneg_left (hlip.trans (by split_ifs <;> norm_num)) hη0).trans_eq (mul_one η))
    hsm).2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiA⟩) c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcA⟩)
  have hφc : φ c = 0 := by simp [φ, collapsedDist_self]
  obtain ⟨b, hbB, hcb⟩ := hcNear
  have hib : 2 * D.inp.t ^ (-4 : ℝ) < (torusL1Dist L i.1 b : ℝ) := by
    by_contra hle; push Not at hle; exact hiFar (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hiA).1, b, hbB, hle⟩)
  have hic : D.inp.t ^ (-4 : ℝ) ≤ (torusL1Dist L c.1 i.1 : ℝ) := by
    have htri : (torusL1Dist L i.1 b : ℝ) ≤ (torusL1Dist L i.1 c.1 : ℝ) + (torusL1Dist L c.1 b : ℝ) := by exact_mod_cast torusL1Dist_triangle L i.1 c.1 b
    rw [torusL1Dist_comm L i.1 c.1] at htri; linarith
  have hQA : D.inp.Q \ A = (D.inp.Q \ D.inp.A0) ∪ T_ext := by
    ext x; simp only [A, Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hxQ, hnot⟩ => if h0 : x ∈ D.inp.A0 then Or.inr (by tauto) else Or.inl ⟨hxQ, h0⟩,
      fun h => h.elim (fun ⟨hxQ, h0⟩ => ⟨hxQ, fun ⟨h1, _⟩ => h0 h1⟩) (fun hxT => ⟨D.inp.hA0_sub_Q (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hT_sub hxT)).1).1, fun ⟨_, hn⟩ => hn hxT⟩)⟩
  have hcd : (1 / 4 : ℝ) * D.inp.t ^ (-4 : ℝ) ≤ collapsedDist L (D.inp.Q \ A) c.1 i.1 := by
    rw [hQA]; have h1 := collapsedDist_union_ge_sub_two_card D.hL3 (D.inp.Q \ D.inp.A0) T_ext c.1 i.1
    have h0 := D.hmetric0 c.1 i.1
    have heh : D.inp.t ^ (-(1 + ehPar)) ≤ D.inp.t ^ (-(103 / 100 : ℝ)) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold ehPar; norm_num)
    linarith [ht_ok.2.2.2.1]
  have hφ_ge : (D.c_D / 96) * D.inp.t ^ (-3 : ℝ) ≤ φ i - φ c := by
    rw [hφc, sub_zero]; dsimp only [φ, η]
    have hmul := mul_le_mul_of_nonneg_left hcd hη0
    have hrel : D.inp.t * D.inp.t ^ (-4 : ℝ) = D.inp.t ^ (-3 : ℝ) := by
      calc D.inp.t * D.inp.t ^ (-4 : ℝ) = D.inp.t ^ (1 : ℝ) * D.inp.t ^ (-4 : ℝ) := by rw [Real.rpow_one]
        _ = D.inp.t ^ (-3 : ℝ) := by rw [← Real.rpow_add ht0]; congr 1; norm_num
    refine (le_of_eq ?_).trans hmul
    calc D.c_D / 96 * D.inp.t ^ (-3 : ℝ) = D.c_D / 24 * (D.inp.t * D.inp.t ^ (-4 : ℝ)) * (1 / 4) := by rw [hrel]; ring
      _ = D.c_D / 24 * D.inp.t * (1 / 4 * D.inp.t ^ (-4 : ℝ)) := by ring
  exact hct.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by have := D.hcD_pos; positivity)).trans ht_ok.2.2.2.2.2.1)

/-- Mask a cut-box matrix onto `(D.inp.A0 \ T_ext) × (D.inp.A0 \ T_ext)` so `st.hCur` obeys exact
Ward column `ℓ²` and `ℓ⁴` caps over all of `Q` while agreeing identically on all active sites. -/
def maskActive {L : ℕ} [NeZero L] (D : HeatEntryData L) (T_ext : Finset (Torus3D L))
    (G : Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ) :
    Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ :=
  fun i j => if i.1 ∈ D.inp.A0 \ T_ext ∧ j.1 ∈ D.inp.A0 \ T_ext then G i j else 0

/-- Exact Ward `ℓ²` column/row bound on `√t • maskActive D T_ext G`: bounded by `heCw D.c_D D.inp.A_bound`. -/
lemma heat_ward_col_norm_le {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (T_ext : Finset (Torus3D L)) (y : Torus3D L → ℂ) (E : ℝ)
    (G : Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ)
    (hreal : ∀ w ∈ D.inp.Q, w ∉ D.inp.A0 \ T_ext → (y w).im = 0)
    (hdamp : ∀ w ∈ D.inp.A0 \ T_ext, D.c_D * D.inp.t ≤ -(y w).im)
    (hAG : cutSchrodingerMat L D.inp.Q y E * G = 1) (hGA : G * cutSchrodingerMat L D.inp.Q y E = 1)
    {c : {w // w ∈ D.inp.Q}} (hcA : c.1 ∈ D.inp.A0 \ T_ext) (hGcc : ‖G c c‖ ≤ 2 * D.inp.A_bound) :
    let h := (Real.sqrt D.inp.t : ℂ) • maskActive D T_ext G
    lpNorm2 (fun i => h i c) ≤ heCw D.c_D D.inp.A_bound ∧
    lpNorm2 (fun j => h c j) ≤ heCw D.c_D D.inp.A_bound := by
  intro h; have ht0 := D.inp.ht_pos; let A := D.inp.A0 \ T_ext
  have hD_nn : ∀ w : {a // a ∈ D.inp.Q}, 0 ≤ cutBoxD D.inp.Q y w := fun w => by
    unfold cutBoxD; by_cases hw : w.1 ∈ A
    · exact le_trans (mul_nonneg D.hcD_pos.le ht0.le) (hdamp w.1 hw)
    · rw [hreal w.1 w.2 hw, neg_zero]
  have hD_supp : ∀ w ∉ qFilter D.inp.Q A, cutBoxD D.inp.Q y w = 0 := fun w hw => by
    simp [cutBoxD, hreal w.1 w.2 (by simpa [qFilter, A] using hw)]
  rw [cutSchrodingerMat_eq_shiftedDissipativeOp] at hAG hGA
  have hpkg := scattering_eq5_package (cutBoxH0 D.inp.Q y) (cutBoxH0_transpose D.inp.Q y)
    (cutBoxD D.inp.Q y) hD_nn (qFilter D.inp.Q A) hD_supp E G hAG hGA
  have hH0H : ((cutBoxH0 D.inp.Q y).map Complex.ofReal).IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congrFun (congrFun (cutBoxH0_transpose D.inp.Q y) i) j)
  have him := (im_diag_eq_sum_dissipative hH0H E hAG hGA c).1
  have hcol_sq : ∑ i : {w // w ∈ D.inp.Q}, ‖h i c‖ ^ 2 ≤ 2 * D.inp.A_bound / D.c_D := by
    have hmul : D.c_D * ∑ i : {w // w ∈ D.inp.Q}, ‖h i c‖ ^ 2 ≤ (G c c).im := by
      rw [him, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
      simp only [h, Matrix.smul_apply, smul_eq_mul, maskActive, hcA, and_true, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
      by_cases hi : i.1 ∈ D.inp.A0 \ T_ext
      · simp only [hi, ↓reduceIte, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht0.le]
        have hd := hdamp i.1 hi; unfold cutBoxD; nlinarith [sq_nonneg ‖G i c‖]
      · simp only [hi, ↓reduceIte, mul_zero, norm_zero, zero_pow two_ne_zero]
        exact mul_nonneg (hD_nn i) (sq_nonneg _)
    have him_le : (G c c).im ≤ 2 * D.inp.A_bound := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hGcc)
    exact (le_div_iff₀ D.hcD_pos).mpr (by linarith)
  have hcol : lpNorm2 (fun i => h i c) ≤ heCw D.c_D D.inp.A_bound :=
    (Real.sqrt_le_sqrt hcol_sq).trans (by unfold heCw; linarith)
  have hrow : lpNorm2 (fun j => h c j) = lpNorm2 (fun i => h i c) := by
    unfold lpNorm2; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    have hsym : G c j = G j c := congrFun (congrFun hpkg.1 j) c
    simp only [h, Matrix.smul_apply, smul_eq_mul, maskActive, hsym, and_comm]
  exact ⟨hcol, hrow.le.trans hcol⟩

/-- Jump bound for `‖c_s * h_{ic}‖` when `omitNearRev D i.1 c s = false`, plus two-factor
weighted pair jump bound. -/
lemma heat_omit_step_bound {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (ht_ok : HeatExecClockOK D.c_D D.C_in D.C_met D.inp.A_bound D.inp.B0 D.inp.lam D.inp.t)
    (hGcc : ∀ {G_cc : ℂ}, ‖G_cc‖ ≤ 2 * D.inp.A_bound →
      ∀ (c : {w // w ∈ D.extCoords}) (s : Bool),
        let cs := heatCoeff D.inp.t (heatDelta (D.inp.b_ext c.1) D.inp.lam D.inp.t_f s) (D.inp.r_ext c.1) G_cc
        ‖cs‖ ≤ heCpt D.C_in * D.inp.lam / Real.sqrt D.inp.t ∧
        (heatIsReversal (D.inp.b_ext c.1) s = false → ‖cs‖ ≤ heCpt D.C_in))
    {G : Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ} {c : {w // w ∈ D.extCoords}}
    (hGcc_le : ‖G (extInQ D c) (extInQ D c)‖ ≤ 2 * D.inp.A_bound)
    (hsp_row : ∀ i : {w // w ∈ D.inp.Q}, i.1 ∈ D.inp.A0 →
      (1 + (torusL1Dist L i.1 c.1 : ℝ)) ^ betaPar * ‖G i (extInQ D c)‖ ≤ 2 * D.inp.A_bound)
    (s : Bool) :
    let cs := heatCoeff D.inp.t (heatDelta (D.inp.b_ext c.1) D.inp.lam D.inp.t_f s) (D.inp.r_ext c.1) (G (extInQ D c) (extInQ D c))
    let h := (Real.sqrt D.inp.t : ℂ) • G
    (∀ i : {w // w ∈ D.inp.Q}, i.1 ∈ D.inp.A0 → HeatBranchState.omitNearRev D i.1 c s = false →
      ‖cs * h i (extInQ D c)‖ ≤ 2 * D.inp.A_bound * heCpt D.C_in * D.inp.t ^ (chiPar * betaPar)) ∧
    (∀ i j : {w // w ∈ D.inp.Q}, i.1 ∈ D.inp.A0 → j.1 ∈ D.inp.A0 →
      HeatBranchState.omitNearRev D i.1 c s = false → HeatBranchState.omitNearRev D j.1 c s = false →
      (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * (‖cs‖ / Real.sqrt D.inp.t) * ‖h i (extInQ D c)‖ * ‖h j (extInQ D c)‖ ≤
        8 * (2 * D.inp.A_bound) ^ 2 * heCpt D.C_in * D.inp.t ^ (chiPar * betaPar)) := by
  intro cs h; have ht0 := D.inp.ht_pos; have ht1 : D.inp.t ≤ 1 := ht_ok.1.1.trans (by norm_num)
  have hsqt_pos : 0 < Real.sqrt D.inp.t := Real.sqrt_pos.mpr ht0
  obtain ⟨hc_all, hc_stay⟩ := hGcc hGcc_le c s
  have hCpt_nn : 0 ≤ heCpt D.C_in := by unfold heCpt; linarith [D.hCin_ge1]
  have hlam1 : D.inp.lam ≤ 1 := (ht_ok.2.1.trans (min_le_left _ _)).trans (by norm_num)
  have h1 : ∀ i : {w // w ∈ D.inp.Q}, i.1 ∈ D.inp.A0 → HeatBranchState.omitNearRev D i.1 c s = false →
      ‖cs * h i (extInQ D c)‖ ≤ 2 * D.inp.A_bound * heCpt D.C_in * D.inp.t ^ (chiPar * betaPar) := fun i hiA homit => by
    have hhi : ‖h i (extInQ D c)‖ = Real.sqrt D.inp.t * ‖G i (extInQ D c)‖ := by
      simp [h, abs_of_nonneg hsqt_pos.le]
    have hGi : ‖G i (extInQ D c)‖ ≤ 2 * D.inp.A_bound := by
      have hw1 : (1 : ℝ) ≤ (1 + (torusL1Dist L i.1 c.1 : ℝ)) ^ betaPar :=
        Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (torusL1Dist L i.1 c.1)]) (by unfold betaPar; norm_num)
      nlinarith [hsp_row i hiA, norm_nonneg (G i (extInQ D c))]
    rw [norm_mul, hhi]
    by_cases hlate : D.inp.t ^ aPar < D.inp.lam
    · by_cases hrev : heatIsReversal (D.inp.b_ext c.1) s = true
      · have hfar : 2 * D.inp.t ^ (-chiPar) < (torusL1Dist L i.1 c.1 : ℝ) := by
          by_contra hle; push Not at hle
          have : HeatBranchState.omitNearRev D i.1 c s = true := by
            unfold HeatBranchState.omitNearRev; simp [hlate, hrev, hle]
          rw [this] at homit; cases homit
        have hw_ge : D.inp.t ^ (-(chiPar * betaPar)) ≤ (1 + (torusL1Dist L i.1 c.1 : ℝ)) ^ betaPar := by
          have hbase : D.inp.t ^ (-chiPar) ≤ 1 + (torusL1Dist L i.1 c.1 : ℝ) := by linarith [Real.rpow_pos_of_pos ht0 (-chiPar)]
          have hr := Real.rpow_le_rpow (Real.rpow_nonneg ht0.le _) hbase (by unfold betaPar; norm_num : (0 : ℝ) ≤ betaPar)
          rwa [← Real.rpow_mul ht0.le, neg_mul] at hr
        have hGfar : ‖G i (extInQ D c)‖ ≤ 2 * D.inp.A_bound * D.inp.t ^ (chiPar * betaPar) := by
          have h1' : D.inp.t ^ (-(chiPar * betaPar)) * ‖G i (extInQ D c)‖ ≤ 2 * D.inp.A_bound :=
            (mul_le_mul_of_nonneg_right hw_ge (norm_nonneg _)).trans (hsp_row i hiA)
          have h2' := mul_le_mul_of_nonneg_left h1' (Real.rpow_nonneg ht0.le (chiPar * betaPar))
          rw [← mul_assoc, ← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero, one_mul] at h2'; linarith
        calc ‖cs‖ * (Real.sqrt D.inp.t * ‖G i (extInQ D c)‖)
            ≤ (heCpt D.C_in * D.inp.lam / Real.sqrt D.inp.t) * (Real.sqrt D.inp.t * (2 * D.inp.A_bound * D.inp.t ^ (chiPar * betaPar))) :=
              mul_le_mul hc_all (mul_le_mul_of_nonneg_left hGfar hsqt_pos.le) (by positivity)
                (div_nonneg (mul_nonneg hCpt_nn D.hlam_pos.le) hsqt_pos.le)
          _ = D.inp.lam * (2 * D.inp.A_bound * heCpt D.C_in * D.inp.t ^ (chiPar * betaPar)) := by field_simp [hsqt_pos.ne']
          _ ≤ 2 * D.inp.A_bound * heCpt D.C_in * D.inp.t ^ (chiPar * betaPar) := by
              nlinarith [mul_nonneg (mul_nonneg (by linarith [D.inp.hA_ge1] : 0 ≤ 2 * D.inp.A_bound) hCpt_nn) (Real.rpow_nonneg ht0.le (chiPar * betaPar))]
      · have hstay : heatIsReversal (D.inp.b_ext c.1) s = false := by cases h' : heatIsReversal (D.inp.b_ext c.1) s <;> simp_all
        have hsq_le : Real.sqrt D.inp.t ≤ D.inp.t ^ (chiPar * betaPar) := by
          rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold chiPar betaPar; norm_num)
        calc ‖cs‖ * (Real.sqrt D.inp.t * ‖G i (extInQ D c)‖)
            ≤ heCpt D.C_in * (D.inp.t ^ (chiPar * betaPar) * (2 * D.inp.A_bound)) :=
              mul_le_mul (hc_stay hstay) (mul_le_mul hsq_le hGi (norm_nonneg _) (Real.rpow_nonneg ht0.le _)) (by positivity) hCpt_nn
          _ = 2 * D.inp.A_bound * heCpt D.C_in * D.inp.t ^ (chiPar * betaPar) := by ring
    · push Not at hlate
      have ha_le : D.inp.t ^ aPar ≤ D.inp.t ^ (chiPar * betaPar) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold aPar chiPar betaPar; norm_num)
      calc ‖cs‖ * (Real.sqrt D.inp.t * ‖G i (extInQ D c)‖)
          ≤ (heCpt D.C_in * D.inp.t ^ (chiPar * betaPar) / Real.sqrt D.inp.t) * (Real.sqrt D.inp.t * (2 * D.inp.A_bound)) :=
            mul_le_mul (hc_all.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hlate.trans ha_le) hCpt_nn) hsqt_pos.le))
              (mul_le_mul_of_nonneg_left hGi hsqt_pos.le) (by positivity)
              (div_nonneg (mul_nonneg hCpt_nn (Real.rpow_nonneg ht0.le _)) hsqt_pos.le)
        _ = 2 * D.inp.A_bound * heCpt D.C_in * D.inp.t ^ (chiPar * betaPar) := by field_simp [hsqt_pos.ne']
  refine ⟨h1, fun i j hiA hjA homi homj => ?_⟩
  have htri : (torusL1Dist L i.1 j.1 : ℝ) ≤ (torusL1Dist L i.1 c.1 : ℝ) + (torusL1Dist L j.1 c.1 : ℝ) := by
    have h := torusL1Dist_triangle L i.1 c.1 j.1; rw [torusL1Dist_comm L c.1 j.1] at h; exact_mod_cast h
  have h2f := spatial_weight_two_factor_le (b := betaPar) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) htri (by unfold betaPar; norm_num)
  have h2b : (2 : ℝ) ^ betaPar ≤ 8 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold betaPar; norm_num : betaPar ≤ 3)).trans (by norm_num)
  have hhi : ‖h i (extInQ D c)‖ = Real.sqrt D.inp.t * ‖G i (extInQ D c)‖ := by simp [h, abs_of_nonneg hsqt_pos.le]
  have hhj : ‖h j (extInQ D c)‖ = Real.sqrt D.inp.t * ‖G j (extInQ D c)‖ := by simp [h, abs_of_nonneg hsqt_pos.le]
  rcases le_total ((1 + (torusL1Dist L i.1 c.1 : ℝ)) ^ betaPar) ((1 + (torusL1Dist L j.1 c.1 : ℝ)) ^ betaPar) with hle | hle
  · rw [max_eq_right hle] at h2f
    have hbd1 : ‖cs‖ * ‖h i (extInQ D c)‖ ≤ 2 * D.inp.A_bound * heCpt D.C_in * D.inp.t ^ (chiPar * betaPar) := by
      simpa [norm_mul] using h1 i hiA homi
    have hbd2 : (1 + (torusL1Dist L j.1 c.1 : ℝ)) ^ betaPar * (‖h j (extInQ D c)‖ / Real.sqrt D.inp.t) ≤ 2 * D.inp.A_bound := by
      rw [hhj, mul_div_cancel_left₀ _ hsqt_pos.ne']; exact hsp_row j hjA
    calc (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * (‖cs‖ / Real.sqrt D.inp.t) * ‖h i (extInQ D c)‖ * ‖h j (extInQ D c)‖
        = (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * (‖h j (extInQ D c)‖ / Real.sqrt D.inp.t) * (‖cs‖ * ‖h i (extInQ D c)‖) := by ring
      _ ≤ (8 * ((1 + (torusL1Dist L j.1 c.1 : ℝ)) ^ betaPar * (‖h j (extInQ D c)‖ / Real.sqrt D.inp.t))) * (‖cs‖ * ‖h i (extInQ D c)‖) := by
          have hm := mul_le_mul_of_nonneg_right (h2f.trans (mul_le_mul_of_nonneg_right h2b (Real.rpow_nonneg (by positivity) _))) (by positivity : 0 ≤ ‖h j (extInQ D c)‖ / Real.sqrt D.inp.t)
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (8 * (2 * D.inp.A_bound)) * (2 * D.inp.A_bound * heCpt D.C_in * D.inp.t ^ (chiPar * betaPar)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbd2 (by norm_num)) hbd1 (by positivity)
            (mul_nonneg (by norm_num) (by linarith [D.inp.hA_ge1]))
      _ = 8 * (2 * D.inp.A_bound) ^ 2 * heCpt D.C_in * D.inp.t ^ (chiPar * betaPar) := by ring
  · rw [max_eq_left hle] at h2f
    have hbd1 : ‖cs‖ * ‖h j (extInQ D c)‖ ≤ 2 * D.inp.A_bound * heCpt D.C_in * D.inp.t ^ (chiPar * betaPar) := by
      simpa [norm_mul] using h1 j hjA homj
    have hbd2 : (1 + (torusL1Dist L i.1 c.1 : ℝ)) ^ betaPar * (‖h i (extInQ D c)‖ / Real.sqrt D.inp.t) ≤ 2 * D.inp.A_bound := by
      rw [hhi, mul_div_cancel_left₀ _ hsqt_pos.ne']; exact hsp_row i hiA
    calc (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * (‖cs‖ / Real.sqrt D.inp.t) * ‖h i (extInQ D c)‖ * ‖h j (extInQ D c)‖
        = (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * (‖h i (extInQ D c)‖ / Real.sqrt D.inp.t) * (‖cs‖ * ‖h j (extInQ D c)‖) := by ring
      _ ≤ (8 * ((1 + (torusL1Dist L i.1 c.1 : ℝ)) ^ betaPar * (‖h i (extInQ D c)‖ / Real.sqrt D.inp.t))) * (‖cs‖ * ‖h j (extInQ D c)‖) := by
          have hm := mul_le_mul_of_nonneg_right (h2f.trans (mul_le_mul_of_nonneg_right h2b (Real.rpow_nonneg (by positivity) _))) (by positivity : 0 ≤ ‖h i (extInQ D c)‖ / Real.sqrt D.inp.t)
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (8 * (2 * D.inp.A_bound)) * (2 * D.inp.A_bound * heCpt D.C_in * D.inp.t ^ (chiPar * betaPar)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbd2 (by norm_num)) hbd1 (by positivity)
            (mul_nonneg (by norm_num) (by linarith [D.inp.hA_ge1]))
      _ = 8 * (2 * D.inp.A_bound) ^ 2 * heCpt D.C_in * D.inp.t ^ (chiPar * betaPar) := by ring

/-- Helper: for any `i ∈ A₀ \ T_ext` and `c ∈ K \ T_ext` (`d(c, B) ≤ t^{-4}`), if live spatial cap `(P1)`
holds on `K × K` and `cutBox_far_entry_decay` holds outside `K`, then `(1 + d(i, c))^β ‖G i c‖ ≤ 2 A_bound`. -/
lemma heat_sp_row_all_A0 {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (ht_ok : HeatExecClockOK D.c_D D.C_in D.C_met D.inp.A_bound D.inp.B0 D.inp.lam D.inp.t)
    (T_ext : Finset (Torus3D L)) (hT_sub : T_ext ⊆ D.extCoords)
    (hT_card : (T_ext.card : ℝ) ≤ D.inp.t ^ (-(1 + ehPar)))
    (y : Torus3D L → ℂ) (E : ℝ) (G : Matrix {w // w ∈ D.inp.Q} {w // w ∈ D.inp.Q} ℂ)
    (hreal : ∀ w ∈ D.inp.Q, w ∉ D.inp.A0 \ T_ext → (y w).im = 0)
    (hdamp : ∀ w ∈ D.inp.A0 \ T_ext, D.c_D * D.inp.t ≤ -(y w).im)
    (hAG : cutSchrodingerMat L D.inp.Q y E * G = 1) (hGA : G * cutSchrodingerMat L D.inp.Q y E = 1)
    (hP1 : ∀ i j : {w // w ∈ D.inp.Q}, i.1 ∈ heatNearSet D.inp → j.1 ∈ heatNearSet D.inp →
      (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * ‖G i j‖ ≤ 2 * D.inp.A_bound)
    {c : {w // w ∈ D.extCoords}} (hcA : c.1 ∈ D.inp.A0 \ T_ext)
    (hcNear : ∃ b ∈ D.inp.B, (torusL1Dist L c.1 b : ℝ) ≤ D.inp.t ^ (-4 : ℝ))
    {i : {w // w ∈ D.inp.Q}} (hiA : i.1 ∈ D.inp.A0 \ T_ext) :
    (1 + (torusL1Dist L i.1 c.1 : ℝ)) ^ betaPar * ‖G i (extInQ D c)‖ ≤ 2 * D.inp.A_bound := by
  by_cases hiK : i.1 ∈ heatNearSet D.inp
  · exact hP1 i (extInQ D c) hiK (Finset.mem_sdiff.mp c.2).1
  · have ht0 := D.inp.ht_pos; have ht1 : D.inp.t ≤ 1 := ht_ok.1.1.trans (by norm_num)
    have hfar := cutBox_far_entry_decay D ht_ok T_ext hT_sub hT_card y E G hreal hdamp hAG hGA (i := i) (c := extInQ D c) hiA hiK hcA hcNear
    have h1d : (1 : ℝ) ≤ 1 + (torusL1Dist L i.1 c.1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (torusL1Dist L i.1 c.1)]
    have hw : (1 + (torusL1Dist L i.1 c.1 : ℝ)) ^ betaPar ≤ 2 * D.inp.t ^ (-10 : ℝ) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le h1d (by unfold betaPar; norm_num : betaPar ≤ 1)
      rw [Real.rpow_one] at h1; have h2 : (torusL1Dist L i.1 c.1 : ℝ) ≤ D.inp.t ^ (-10 : ℝ) := D.hQ_diam i.1 i.2 (extInQ D c).1 (extInQ D c).2
      have h3 : (1 : ℝ) ≤ D.inp.t ^ (-10 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by norm_num); linarith only [h1, h2, h3]
    have h500 : D.inp.t ^ (500 : ℕ) = D.inp.t ^ (500 : ℝ) := (Real.rpow_natCast D.inp.t 500).symm
    have hmul := mul_le_mul hw hfar (norm_nonneg _) (by positivity)
    have hprod : 2 * D.inp.t ^ (-10 : ℝ) * D.inp.t ^ (500 : ℕ) = 2 * D.inp.t ^ (490 : ℝ) := by
      rw [h500, mul_assoc, ← Real.rpow_add ht0]; congr 2; norm_num
    have hle1 : D.inp.t ^ (490 : ℝ) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by norm_num)
    rw [hprod] at hmul; linarith only [hmul, hle1, D.inp.hA_ge1]

end ConcreteHeatProcess

end

end Anderson3D.HeatExec
