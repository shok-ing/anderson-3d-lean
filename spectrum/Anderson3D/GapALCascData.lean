import Anderson3D.GapALCascTile
import Anderson3D.GapALSlot

/-!
# Part A, channel `L`: cascades at one prestate

Everything in this file refers to one tile state `st` with the bounds `PortPre`; the run and its
stop rule do not occur. `CascData` lists the port data of one finished cascade (queried set, marked
set, port coefficients) and `CascOut` the possible outcomes of a reversal at `x`: an abort, which
is an event of the second order, or a finished cascade. `casc_avg_sq_le` is the averaged square of
the increments.
-/

namespace Anderson3D.GapALCasc

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapAL
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- A graph Laplacian in the new basis, through the mixed norm of its output. -/
theorem rieszN_sq_le_mix (T : TileConfig P H s l) {w : PortIdx T → PortIdx T → ℝ}
    (hsym : ∀ a b, w b a = w a b) (b : PortIdx T → ℂ) :
    Traces.vecNormSq (rieszN T w *ᵥ b) ≤ 18 * mixN T.t (lapOut w (tInv T *ᵥ b)) := by
  have h2 : lapOut w (tInv T *ᵥ b) = lapC w *ᵥ (tInv T *ᵥ b) :=
    funext fun a => (lapC_mulVec w _ a).symm
  have h1 : rieszN T w *ᵥ b = tInv T *ᵥ lapOut w (tInv T *ᵥ b) := by
    rw [h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, rieszN]
  have h3 : ∑ a, lapOut w (tInv T *ᵥ b) a = 0 := by
    rw [h2]; exact sum_lapC_mulVec hsym (tInv T *ᵥ b)
  rw [h1]
  exact tInv_dual_le_lin T _ h3

/-- Port data of one finished cascade from the site `x`: `mk` marked, `Z` queried, `V_Z` the ports
over `Z`, `S` the surviving ports. -/
structure CascData (T : TileConfig P H s l) (st : TileExecState P H T) (x : Torus3D H.L)
    (hx_Q0 : x ∈ T.Q_0) (C_pre C_8 C_cross C_B C_casc : ℝ) (mk Z : Finset (Torus3D H.L))
    (V_Z S : Finset (PortIdx T)) (rep : Torus3D H.L → PortIdx T)
    (C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ) : Prop where
  x_mem : x ∈ Z
  ball : ∀ z ∈ Z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0
  mk_card : (mk.card : ℝ) ≤ C_B
  Z_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar)
  VZ_card : (V_Z.card : ℝ) ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar)
  rep_x : rep x = bitPortOf T x hx_Q0
  rep_VZ : ∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z
  S_iff : ∀ u : PortIdx T, u ∈ S ↔ 0 < tilePortMass2 T st u ∧ portSite T u ∈ st.curSt.activeSet \ Z
  VZ_iff : ∀ u : PortIdx T, u ∈ V_Z ↔ portSite T u ∈ Z ∧ 0 < tilePortMass2 T st u
  C_any : ∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t)
  C_unm : ∀ z z' : {z // z ∈ Z}, (z.1 ∉ mk ∨ z'.1 ∉ mk) → ‖C_port z z'‖ ≤ C_casc
  dist : ∀ z ∈ mk, ∀ i ∈ st.curSt.activeSet \ Z, T.R0 < ResetGeom.torusLinfDist H.L z i
  mkT : ∀ u : PortIdx T, portSite T u ∈ st.curSt.activeSet \ Z → ∀ z ∈ mk,
    ‖tilePortT T st u (rep z)‖ ≤ C_pre * Real.sqrt T.t * T.t ^ (Freedman.betaPar * Freedman.uPar)
  ward : ∀ z ∈ Z, ∀ u : PortIdx T,
    ‖∑ q ∈ Finset.univ \ V_Z, (tilePortP T st q : ℂ) * star (tilePortT T st u q) *
        tilePortT T st (rep z) q‖ ≤
      C_cross * (‖st.fullG (portSite T u) z‖ + ((V_Z.card : ℝ) + 1) * T.t)
  gram : ∀ z ∈ Z, Traces.OpNormLe
    (Matrix.diagonal (fun i => tilePortT T st i (rep z)) * (tilePortT T st).map (starRingEnd ℂ))
    (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2))
  D_inv :
    let w0 : PortIdx T → PortIdx T → ℝ := fun a b =>
      tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
    let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
    let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
    ∀ a b : {v // v ∈ V_Z}, |MD⁻¹ a b| ≤ 4 / P_min ^ 2
  w_symm : ∀ a b, cascWeight T st Z rep C_port V_Z S b a = cascWeight T st Z rep C_port V_Z S a b

/-- Outcomes of a reversal at `x`, for the increment `D` in the new Riesz basis. `e2` is the event
of the second order; outside it only `x` is marked, and the port coefficient at `x` is `c` up to a
bounded error. -/
def CascOut (T : TileConfig P H s l) (st : TileExecState P H T) (x : Torus3D H.L)
    (hx_Q0 : x ∈ T.Q_0) (C_pre C_8 C_cross C_B C_casc : ℝ) (c : ℂ) (e2 : Prop)
    (D : Matrix (PortIdx T) (PortIdx T) ℂ) : Prop :=
  (e2 ∧ D = 0) ∨ ∃ (mk Z : Finset (Torus3D H.L)) (V_Z S : Finset (PortIdx T))
    (rep : Torus3D H.L → PortIdx T) (C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ)
    (h : CascData T st x hx_Q0 C_pre C_8 C_cross C_B C_casc mk Z V_Z S rep C_port),
    D = rieszN T (cascWeight T st Z rep C_port V_Z S) ∧
      (¬ e2 → mk = {x} ∧ ‖C_port ⟨x, h.x_mem⟩ ⟨x, h.x_mem⟩ - c‖ ≤ C_casc * (Z.card : ℝ))

/-- Constant of `casc_avg_sq_le`. -/
def cCascV (P : ScaleParams) (C_pre C_8 C_cross C_B C_casc : ℝ) : ℝ :=
  18 * tileCascK P C_pre C_8 C_cross C_B C_casc * (8 * C_B + 2)

lemma cCascV_nonneg {C_pre C_8 C_cross C_B C_casc : ℝ} (hC : 0 < C_pre) (hCB : 0 < C_B) :
    0 ≤ cCascV P C_pre C_8 C_cross C_B C_casc := by
  have := tileCascK_nonneg (P := P) (C_8 := C_8) (C_cross := C_cross) (C_casc := C_casc) hC hCB
  unfold cCascV; positivity

open Classical in
/-- **Averaged square of the reversals at `x`.** `wt` are the weights of the remaining sample,
`Rev` the reversal at `x` and `E2` the event of the second order. -/
theorem casc_avg_sq_le {C_pre C_8 C_cross C_B C_casc : ℝ}
    (hC_pre : 1 ≤ C_pre) (hC8 : 0 < C_8) (hCcr : 0 < C_cross) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc)
    {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : PortPre T st C_pre) (ht1 : T.t ≤ 1) (hlam1 : H.lam ≤ 1)
    (hlate : T.isLate = true) {x : Torus3D H.L} (hx_Q0 : x ∈ T.Q_0) {U : Type*} [Fintype U]
    (wt : U → ℝ) (hwt : ∀ u, 0 ≤ wt u) (Rev E2 : U → Prop)
    (hE1 : ∑ u, (if Rev u then wt u else 0) ≤ 2 * T.t / H.lam ^ 2)
    (hE2 : ∑ u, (if E2 u then wt u else 0) ≤
      8 * C_B * T.t ^ (-3 * Freedman.uPar) * (T.t / H.lam ^ 2) ^ 2)
    (D : U → Matrix (PortIdx T) (PortIdx T) ℂ) (c : ℂ)
    (hout : ∀ u, Rev u → CascOut T st x hx_Q0 C_pre C_8 C_cross C_B C_casc c (E2 u) (D u))
    (b : PortIdx T → ℂ) :
    let F0 := TrialUpdates.entryF (tilePortT T st)
    let f := tInv T *ᵥ b
    ∑ u, wt u * (if Rev u then Traces.vecNormSq (D u *ᵥ b) else 0) ≤
      cCascV P C_pre C_8 C_cross C_B C_casc *
        (T.t ^ Freedman.sPar * TrialUpdates.localEdgeEnergy F0 f (bitPortOf T x hx_Q0) +
          T.t ^ (1 / 2 : ℝ) * TrialUpdates.localEnergyB F0 (ballPorts T x) f) := by
  intro F0 f
  have ht_pos := T.t_pos
  have hC_pos : 0 < C_pre := by linarith
  have hCB_pos : 0 < C_B := by linarith
  have hF : ∀ i j, 0 ≤ F0 i j := fun _ _ => sq_nonneg _
  set Ep := TrialUpdates.localEdgeEnergy F0 f (bitPortOf T x hx_Q0)
  set Bb := TrialUpdates.localEnergyB F0 (ballPorts T x) f
  have hEp_nn : 0 ≤ Ep := edge_nonneg hF f _
  have hBb_nn : 0 ≤ Bb := localEnergyB_nonneg hF _ f
  set K := tileCascK P C_pre C_8 C_cross C_B C_casc with hK
  have hK_nn : 0 ≤ K := tileCascK_nonneg hC_pos hCB_pos
  set g := T.t ^ Freedman.sPar
  have hg0 : 0 < g := Real.rpow_pos_of_pos ht_pos _
  have hg1 : g ≤ 1 := Real.rpow_le_one ht_pos.le ht1 (by unfold Freedman.sPar; norm_num)
  have hlt_lam : T.t ^ Freedman.aPar < H.lam := of_decide_eq_true hlate
  have hlam_pos : 0 < H.lam := lt_trans (Real.rpow_pos_of_pos ht_pos _) hlt_lam
  have ht_lam := tile_isLate_t_div_lamSq hlate
  set m21 := T.t ^ (-21 * Freedman.uPar) with hm21
  have hm21p : 0 < m21 := Real.rpow_pos_of_pos ht_pos _
  set lt := H.lam ^ 2 / T.t with hlt
  have hlt0 : 0 < lt := by positivity
  set U1 := 18 * (K * (lt * g * Ep + m21 * Bb)) with hU1
  set U2 := 18 * (K * (lt * g * Bb)) with hU2
  have hU1n : 0 ≤ U1 := by positivity
  have hU2n : 0 ≤ U2 := by positivity
  have hpt : ∀ u, (if Rev u then Traces.vecNormSq (D u *ᵥ b) else 0) ≤
      (if Rev u then U1 else 0) + (if E2 u then U2 else 0) := fun u => by
    have hU2i : 0 ≤ (if E2 u then U2 else 0) := by split_ifs; exacts [hU2n, le_rfl]
    by_cases hr : Rev u
    · rw [ite_eq_left hr, ite_eq_left hr]
      rcases hout u hr with ⟨_, h0⟩ | ⟨mk, Z, V_Z, S, rep, C_port, h, hD, hmk⟩
      · rw [h0, Matrix.zero_mulVec]
        have h1 : Traces.vecNormSq (0 : PortIdx T → ℂ) = 0 := by simp [Traces.vecNormSq]
        rw [h1]
        exact add_nonneg hU1n hU2i
      · have hsq := rieszN_sq_le_mix T h.w_symm b
        rw [← hD] at hsq
        have hmain := tile_cascade_mix hC_pre hC8 hCcr hCB hCc hpre ht1 hlam_pos.le hlam1 hx_Q0
          h.ball h.mk_card h.Z_card h.VZ_card h.rep_x h.rep_VZ h.S_iff h.VZ_iff h.C_any h.C_unm
          h.dist h.mkT h.ward h.gram h.D_inv f
        by_cases he2 : E2 u
        · rw [ite_eq_left he2]
          refine hsq.trans ?_
          have h2 := hmain.2
          have h3 : 0 ≤ K * (lt * g * Ep) := by positivity
          rw [hU1, hU2]; linarith
        · rw [ite_eq_right he2, add_zero]
          exact hsq.trans (mul_le_mul_of_nonneg_left (hmain.1 (hmk he2).1) (by norm_num))
    · rw [ite_eq_right hr, ite_eq_right hr, zero_add]
      exact hU2i
  have hsum : ∑ u, wt u * (if Rev u then Traces.vecNormSq (D u *ᵥ b) else 0) ≤
      (∑ u, (if Rev u then wt u else 0)) * U1 + (∑ u, (if E2 u then wt u else 0)) * U2 := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    refine (mul_le_mul_of_nonneg_left (hpt u) (hwt u)).trans_eq ?_
    rw [mul_add, mul_ite, mul_ite, mul_zero, ite_mul, ite_mul, zero_mul, zero_mul]
  refine hsum.trans ?_
  have e1 := mul_le_mul_of_nonneg_right hE1 hU1n
  have e2 := mul_le_mul_of_nonneg_right hE2 hU2n
  set m3 := T.t ^ (-3 * Freedman.uPar)
  set y := T.t / H.lam ^ 2 with hy
  have hy0 : 0 < y := by positivity
  have hylt : y * lt = 1 := by rw [hy, hlt]; field_simp
  have hm3p : 0 < m3 := Real.rpow_pos_of_pos ht_pos _
  have hsmall : y * m21 ≤ T.t ^ (1 / 2 : ℝ) := by
    refine (mul_le_mul_of_nonneg_right ht_lam.2 hm21p.le).trans ?_
    rw [hm21, ← Real.rpow_add ht_pos]
    exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1
      (by unfold Freedman.aPar Freedman.uPar; norm_num)
  have hm : m3 ≤ m21 :=
    Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by unfold Freedman.uPar; norm_num)
  have hsmall3 : y * m3 * g ≤ T.t ^ (1 / 2 : ℝ) :=
    (mul_le_of_le_one_right (by positivity) hg1).trans
      ((mul_le_mul_of_nonneg_left hm hy0.le).trans hsmall)
  have f1 : 2 * T.t / H.lam ^ 2 * U1 = 18 * K * (2 * (g * Ep) + 2 * (y * m21 * Bb)) := by
    have : 2 * T.t / H.lam ^ 2 * U1 =
        18 * K * (2 * ((y * lt) * (g * Ep)) + 2 * (y * m21 * Bb)) := by rw [hU1, hy]; ring
    rw [this, hylt, one_mul]
  have f2 : 8 * C_B * m3 * y ^ 2 * U2 = 18 * K * (8 * C_B * (y * m3 * g * Bb)) := by
    have : 8 * C_B * m3 * y ^ 2 * U2 =
        18 * K * (8 * C_B * ((y * lt) * (y * m3 * g * Bb))) := by rw [hU2]; ring
    rw [this, hylt, one_mul]
  rw [f1] at e1
  rw [f2] at e2
  have g1 := mul_le_mul_of_nonneg_right hsmall hBb_nn
  have g2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall3 hBb_nn)
    (by positivity : 0 ≤ 8 * C_B)
  have g3 : 0 ≤ 8 * C_B * (g * Ep) := by positivity
  have g4 := mul_le_mul_of_nonneg_left
    (show 2 * (g * Ep) + 2 * (y * m21 * Bb) + 8 * C_B * (y * m3 * g * Bb) ≤
      (8 * C_B + 2) * (g * Ep + T.t ^ (1 / 2 : ℝ) * Bb) by linarith)
    (by positivity : 0 ≤ 18 * K)
  unfold cCascV
  rw [← hK]
  linarith

end

end Anderson3D.GapALCasc
