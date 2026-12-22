import Anderson3D.GapALSlot

/-!
# Part A, channel `L`: what the cascade estimates use of the prestate condition

`PortPre T st C_pre` lists the bounds on the ports and on the inverse at one tile state. They are
proved from the prestate condition (`portPre_of_condP`); the cascade estimates use only them, so
they do not depend on the form of that condition or on the passive set.
-/

namespace Anderson3D.GapALCasc

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapAL
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Port and inverse bounds at one tile state. -/
structure PortPre (T : TileConfig P H s l) (st : TileExecState P H T) (C_pre : ℝ) : Prop where
  hC_ge1 : 1 ≤ C_pre
  hGsym : st.fullGᵀ = st.fullG
  bounds : ∀ p : PortIdx T,
    0 ≤ tilePortMass2 T st p ∧ tilePortMass2 T st p ≤ 1 ∧ 0 ≤ tilePortP T st p ∧ tilePortP T st p ≤ P.C_r / P.c_A ∧
    (0 < tilePortMass2 T st p → Real.sqrt (min P.w P.q) * (P.c_r / P.C_A) ≤ tilePortP T st p ∧
      portSite T p ∈ st.curSt.activeSet)
  ent :
    let C_f : ℝ := C_pre ^ 2
    let C_row : ℝ := 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2)
    let C_H : ℝ := 4 * (C_pre + C_pre ^ 4)
    (∀ u v : PortIdx T, TrialUpdates.entryF (tilePortT T st) u v ≤ C_f * T.t) ∧
    (∀ i : Torus3D H.L, ∑ j : Torus3D H.L, ‖tilePhysH T st i j‖ ^ 2 ≤ C_row / 2) ∧
    (∀ u : PortIdx T, ∑ v : PortIdx T, TrialUpdates.entryF (tilePortT T st) u v ≤ C_row) ∧
    (∀ u : PortIdx T, ∑ v : PortIdx T, TrialUpdates.entryF (tilePortT T st) u v ^ 2 ≤ C_H * T.Hscale)
  G_le :
    (∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet, ‖st.fullG i j‖ ≤ (C_pre + P.C_r) / P.c_A) ∧
    (∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet, T.R0 < ResetGeom.torusLinfDist H.L i j →
      ‖st.fullG i j‖ ≤ (C_pre / P.c_A) * T.t ^ (Freedman.betaPar * Freedman.uPar)) ∧
    (∀ a : PortIdx T, 0 < tilePortMass2 T st a →
      ∑ p : PortIdx T, (if 0 < tilePortMass2 T st p then
        TrialUpdates.entryF (tilePortT T st) a p * ‖st.fullG (portSite T a) (portSite T p)‖ ^ 2 else 0) ≤
        (2 * C_pre ^ 2 * ((C_pre + P.C_r) / P.c_A) ^ 2 + 2 * C_pre / P.c_A ^ 2) * T.t ^ Freedman.deltaPar)
  op :
    let C_T : ℝ := 2 * (P.C_A / (P.q * P.c_r) + P.C_r)
    Traces.OpNormLe (tilePhysH T st) (C_T / (2 * Real.sqrt T.t)) ∧
    Traces.OpNormLe (tilePortT T st) (C_T / Real.sqrt T.t)
  pos : ∀ i j : PortIdx T, tilePortT T st i j ≠ 0 → cPmin P ≤ tilePortP T st i ∧ cPmin P ≤ tilePortP T st j

/-- The bounds hold under the original prestate condition. -/
theorem portPre_of_condP {T : TileConfig P H s l} {A_pass C_pre : ℝ} {st : TileExecState P H T}
    (hpre : TilePrestateCondP P H T A_pass C_pre st) (ht1 : T.t ≤ 1) : PortPre T st C_pre where
  hC_ge1 := hpre.hC_ge1
  hGsym := hpre.hGsym
  bounds := GapACond.tilePrestate_portP_bounds hpre
  ent := GapACond.tilePrestate_portT_entry_row_fourth hpre ht1
  G_le := GapACond.tilePrestate_G_norm_le hpre ht1
  op := GapACond.tilePrestate_portT_opNormLe hpre ht1
  pos := (GapACond.tilePrestate_portP_pos_of_T_ne hpre).2.2.1

variable {T : TileConfig P H s l} {st : TileExecState P H T} {C_pre : ℝ}

lemma PortPre.hC_pos (h : PortPre T st C_pre) : 0 < C_pre := lt_of_lt_of_le one_pos h.hC_ge1

/-- The abstract port bounds. -/
lemma PortPre.portBd (h : PortPre T st C_pre) :
    PortBd (tilePortT T st) (tilePortP T st) (cPm P) (C_pre ^ 2 * T.t) (cRow P C_pre) where
  sym := fun a b => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose h.hGsym) a) b
  P_nn := fun a => (h.bounds a).2.2.1
  P_le := fun a => (h.bounds a).2.2.2.1
  ent := h.ent.1
  row := h.ent.2.2.1
  Pm_nn := (cPm_pos P).le
  A_nn := mul_nonneg (sq_nonneg _) T.t_pos.le
  R_nn := (cRow_pos P h.hC_pos).le

/-- Edge sum from the broad comparison. -/
theorem PortPre.edge_sum (h : PortPre T st C_pre) (hbr : BroadN T C_pre st)
    (f : PortIdx T → ℂ) (v : Torus3D H.L → ℂ) :
    ∑ i : PortIdx T, ∑ j : PortIdx T, TrialUpdates.entryF (tilePortT T st) i j * ‖f i - f j‖ ^ 2 ≤
      cKB P C_pre * tEnergy T f v := by
  have hPmin_pos := cPmin_pos P
  have hbroad := hbr f v
  unfold TrialUpdates.portDirichlet at hbroad
  have hle : cPmin P ^ 2 * ∑ i : PortIdx T, ∑ j : PortIdx T,
      TrialUpdates.entryF (tilePortT T st) i j * ‖f i - f j‖ ^ 2 ≤
      ∑ i : PortIdx T, ∑ j : PortIdx T, tilePortP T st i * tilePortP T st j *
        TrialUpdates.entryF (tilePortT T st) i j * ‖f i - f j‖ ^ 2 := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases h0 : tilePortT T st i j = 0
    · simp [TrialUpdates.entryF, h0]
    · obtain ⟨hi, hj⟩ := h.pos i j h0
      have hPP : cPmin P ^ 2 ≤ tilePortP T st i * tilePortP T st j := by
        rw [sq]; exact mul_le_mul hi hj hPmin_pos.le (le_trans hPmin_pos.le hi)
      have := mul_le_mul_of_nonneg_right hPP
        (mul_nonneg (sq_nonneg ‖tilePortT T st i j‖) (sq_nonneg ‖f i - f j‖))
      unfold TrialUpdates.entryF; linarith
  unfold cKB
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos (cPmin_pos P))]; linarith

end

end Anderson3D.GapALCasc
