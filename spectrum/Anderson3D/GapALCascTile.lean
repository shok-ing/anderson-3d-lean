import Anderson3D.GapALCascPre
import Anderson3D.GapACondLVarBase
import Anderson3D.GapALCascMain

/-!
# Part A, channel `L`: one cascade of a tile in the mixed norm

`cascade_mix` for the port matrices of a tile state. The hypotheses on the
queried set `Z`, the marked set `mk` and the port coefficients are those of
`step_L_var_casc_pt_lin`, `step_L_var_casc_pt_quad`, `step_L_var_casc_pt_sch`.
-/

namespace Anderson3D.GapALCasc

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapACond
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Row-sum constant of the port matrix, made `≥ 1`. -/
def cascCrow (P : ScaleParams) (C_pre : ℝ) : ℝ :=
  4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2) + 1

/-- Ward row constant. -/
def cascR (P : ScaleParams) (C_pre C_cross C_B : ℝ) : ℝ :=
  C_cross * ((C_pre + P.C_r) / P.c_A + 3 * C_B)

/-- Schur bridge constant. -/
def cascKs (P : ScaleParams) : ℝ :=
  (P.C_r / P.c_A) ^ 4 * (4 / (Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)) ^ 2)

/-- Constant of `tile_cascade_mix`. -/
def tileCascK (P : ScaleParams) (C_pre C_8 C_cross C_B C_casc : ℝ) : ℝ :=
  cascK (P.C_r / P.c_A) (cascCrow P C_pre) C_8 (2 * (P.C_A / (P.q * P.c_r) + P.C_r)) C_casc
    (C_pre ^ 2) (cascR P C_pre C_cross C_B) (cascKs P) C_B * (2 * C_B) ^ 7

/-- Ports in the cascade ball of `x`. -/
def ballPorts (T : TileConfig P H s l) (x : Torus3D H.L) : Finset (PortIdx T) :=
  Finset.univ.filter fun p => ResetGeom.torusLinfDist H.L x (portSite T p) ≤ (T.B_cap + 1) * T.R0

/-- Complex bridge of the queried set. -/
def cascS (T : TileConfig P H s l) (st : TileExecState P H T) (Z : Finset (Torus3D H.L))
    (rep : Torus3D H.L → PortIdx T) (C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ)
    (a j : PortIdx T) : ℂ :=
  ∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z},
    C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) j

/-- Laplacian Schur bridge of the deleted ports. -/
def cascSchur (T : TileConfig P H s l) (st : TileExecState P H T) (V_Z : Finset (PortIdx T))
    (a j : PortIdx T) : ℝ :=
  let w0 : PortIdx T → PortIdx T → ℝ := fun a b =>
    tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
  let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1;
  -∑ u : {v // v ∈ V_Z}, ∑ v : {v // v ∈ V_Z}, w0 a u.1 * MD⁻¹ u v * w0 v.1 j

/-- Weight of one cascade: linear part, quadratic part and Schur bridge on the survivors `S`. -/
def cascWeight (T : TileConfig P H s l) (st : TileExecState P H T) (Z : Finset (Torus3D H.L))
    (rep : Torus3D H.L → PortIdx T) (C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ)
    (V_Z S : Finset (PortIdx T)) (a j : PortIdx T) : ℝ :=
  (if a ∈ S ∧ j ∈ S then tilePortP T st a * tilePortP T st j *
      (-2 * (star (tilePortT T st a j) * cascS T st Z rep C_port a j).re) else 0) +
    (if a ∈ S ∧ j ∈ S then tilePortP T st a * tilePortP T st j *
      ‖cascS T st Z rep C_port a j‖ ^ 2 else 0) +
    (if a ∈ S ∧ j ∈ S then cascSchur T st V_Z a j else 0)

lemma localEnergyB_singleton {Port : Type*} [Fintype Port] (F : Matrix Port Port ℝ) (p : Port)
    (f : Port → ℂ) : TrialUpdates.localEnergyB F {p} f = TrialUpdates.localEdgeEnergy F f p := by
  unfold TrialUpdates.localEnergyB; simp

lemma tileCascK_nonneg {C_pre C_8 C_cross C_B C_casc : ℝ} (hC : 0 < C_pre) (hCB : 0 < C_B) :
    0 ≤ tileCascK P C_pre C_8 C_cross C_B C_casc := by
  have := P.hcA_pos
  have := lt_of_lt_of_le P.hcA_pos P.hcA_le
  have := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have := P.hq0
  have := P.hcr_pos
  have : 0 ≤ cascCrow P C_pre := by unfold cascCrow; positivity
  unfold tileCascK cascK; positivity

set_option maxHeartbeats 1600000 in
/-- **One cascade of a tile.** `mk` marked, `Z` queried. For `mk = {x}` the leading term only
contains the edge energy at the port of `x`. -/
theorem tile_cascade_mix {C_pre C_8 C_cross C_B C_casc : ℝ}
    (hC_pre : 1 ≤ C_pre) (hC8 : 0 < C_8) (hCcr : 0 < C_cross) (hCB : 1 ≤ C_B) (hCc : 1 ≤ C_casc)
    {T : TileConfig P H s l} {st : TileExecState P H T}
    (hpre : PortPre T st C_pre) (ht1 : T.t ≤ 1) (hlam_nn : 0 ≤ H.lam)
    (hlam1 : H.lam ≤ 1)
    {x : Torus3D H.L} (hx_Q0 : x ∈ T.Q_0) {Z mk : Finset (Torus3D H.L)} {V_Z S : Finset (PortIdx T)}
    {rep : Torus3D H.L → PortIdx T} {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ}
    (hZ_ball : ∀ z ∈ Z, ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0)
    (hmk_card : (mk.card : ℝ) ≤ C_B)
    (hZ_card : (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar))
    (hVZ_card : (V_Z.card : ℝ) ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar))
    (hrep_x : rep x = bitPortOf T x hx_Q0) (hrep_VZ : ∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z)
    (hS_iff : ∀ u : PortIdx T, u ∈ S ↔ 0 < tilePortMass2 T st u ∧ portSite T u ∈ st.curSt.activeSet \ Z)
    (hVZ_iff : ∀ u : PortIdx T, u ∈ V_Z ↔ portSite T u ∈ Z ∧ 0 < tilePortMass2 T st u)
    (hC_any : ∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t))
    (hC_unm : ∀ z z' : {z // z ∈ Z}, (z.1 ∉ mk ∨ z'.1 ∉ mk) → ‖C_port z z'‖ ≤ C_casc)
    (hdist : ∀ z ∈ mk, ∀ i ∈ st.curSt.activeSet \ Z, T.R0 < ResetGeom.torusLinfDist H.L z i)
    (hmkT : ∀ u : PortIdx T, portSite T u ∈ st.curSt.activeSet \ Z → ∀ z ∈ mk,
      ‖tilePortT T st u (rep z)‖ ≤ C_pre * Real.sqrt T.t * T.t ^ (Freedman.betaPar * Freedman.uPar))
    (hward_Z : ∀ z ∈ Z, ∀ u : PortIdx T,
      ‖∑ q ∈ Finset.univ \ V_Z, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st (rep z) q‖ ≤
        C_cross * (‖st.fullG (portSite T u) z‖ + ((V_Z.card : ℝ) + 1) * T.t))
    (hgram_Z : ∀ z ∈ Z, Traces.OpNormLe (Matrix.diagonal (fun i => tilePortT T st i (rep z)) * (tilePortT T st).map (starRingEnd ℂ))
      (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2)))
    (hD_inv :
      let w0 : PortIdx T → PortIdx T → ℝ := fun a b => tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
      let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
      let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
      ∀ a b : {v // v ∈ V_Z}, |MD⁻¹ a b| ≤ 4 / P_min ^ 2)
    (f : PortIdx T → ℂ) :
    let F0 := TrialUpdates.entryF (tilePortT T st)
    let M := mixN T.t (lapOut (cascWeight T st Z rep C_port V_Z S) f)
    let K := tileCascK P C_pre C_8 C_cross C_B C_casc
    let Bb := TrialUpdates.localEnergyB F0 (ballPorts T x) f
    (mk = {x} → M ≤ K * (H.lam ^ 2 / T.t * T.t ^ Freedman.sPar *
        TrialUpdates.localEdgeEnergy F0 f (bitPortOf T x hx_Q0) +
        T.t ^ (-21 * Freedman.uPar) * Bb)) ∧
      M ≤ K * (H.lam ^ 2 / T.t * T.t ^ Freedman.sPar * Bb + T.t ^ (-21 * Freedman.uPar) * Bb) := by
  intro F0 M K Bb
  have ht_pos := T.t_pos
  have hsqt := Real.sqrt_pos.mpr ht_pos
  have hC_pos : 0 < C_pre := by linarith
  have hCB_pos : 0 < C_B := by linarith
  have hCc_pos : 0 < C_casc := by linarith
  have hcA := P.hcA_pos
  have hCA := lt_of_lt_of_le P.hcA_pos P.hcA_le
  have hCr := lt_of_lt_of_le P.hcr_pos P.hcr_le
  have hq := P.hq0
  have hcr := P.hcr_pos
  have hPmin_pos : 0 < Real.sqrt (min P.q P.w) * (P.c_r / P.C_A) :=
    mul_pos (Real.sqrt_pos.mpr (lt_min P.hq0 P.hw_pos)) (div_pos P.hcr_pos hCA)
  have her := hpre.ent
  have hG_bd := hpre.G_le
  have hTsym : ∀ a b, tilePortT T st b a = tilePortT T st a b := fun a b => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (tilePortT_transpose hpre.hGsym) a) b
  have hFsym : ∀ a b, F0 b a = F0 a b := fun a b => by
    unfold F0 TrialUpdates.entryF; rw [hTsym a b]
  have hF : ∀ i j, 0 ≤ F0 i j := fun _ _ => sq_nonneg _
  have hrpow : ∀ e1 e2 : ℝ, e2 ≤ e1 → T.t ^ e1 ≤ T.t ^ e2 := fun e1 e2 h =>
    Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 h
  have hsqr : ∀ e : ℝ, (T.t ^ e) ^ 2 = T.t ^ (2 * e) := fun e => by
    rw [← Real.rpow_natCast (T.t ^ e) 2, ← Real.rpow_mul ht_pos.le]; congr 1; push_cast; ring
  have hge1 : (1 : ℝ) ≤ T.t ^ (-3 * Freedman.uPar) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num)
  have hVZ_t : ((V_Z.card : ℝ) + 1) * T.t ≤ 3 * C_B * T.t ^ (1 - 3 * Freedman.uPar) := by
    have hge : (1 : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar) := one_le_mul_of_one_le_of_one_le hCB hge1
    calc ((V_Z.card : ℝ) + 1) * T.t ≤ (3 * C_B * T.t ^ (-3 * Freedman.uPar)) * T.t :=
          mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
      _ = 3 * C_B * T.t ^ (1 - 3 * Freedman.uPar) := by
          rw [mul_assoc]; congr 1; conv_lhs => rhs; rw [← Real.rpow_one T.t]
          rw [← Real.rpow_add ht_pos]; congr 1; ring
  have hVZ_t1 : ((V_Z.card : ℝ) + 1) * T.t ≤ 3 * C_B :=
    hVZ_t.trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one ht_pos.le ht1 (by unfold Freedman.uPar; norm_num)))
  have hZact : ∀ z ∈ Z, z ∈ st.curSt.activeSet := fun z hz => by
    have h1 := (hVZ_iff _).mp (hrep_VZ z hz).2
    have h2 := ((hpre.bounds (rep z)).2.2.2.2 h1.2).2
    rwa [(hrep_VZ z hz).1] at h2
  have hW_S_eq : ∀ z : {z // z ∈ Z}, ∀ a : PortIdx T,
      ∑ j ∈ S, (tilePortP T st j : ℂ) * star (tilePortT T st a j) * tilePortT T st (rep z.1) j =
      ∑ j ∈ Finset.univ \ V_Z,
        (tilePortP T st j : ℂ) * star (tilePortT T st a j) * tilePortT T st (rep z.1) j := fun z a => by
    refine Finset.sum_subset (fun j hj => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hv =>
      (Finset.mem_sdiff.mp ((hS_iff j).mp hj).2).2 ((hVZ_iff j).mp hv).1⟩) fun j hj hnot => ?_
    have hj_nv : j ∉ V_Z := (Finset.mem_sdiff.mp hj).2
    have hnm : ¬(0 < tilePortMass2 T st j) := fun hm => by
      have hact : portSite T j ∈ st.curSt.activeSet := ((hpre.bounds j).2.2.2.2 hm).2
      have hnz : portSite T j ∉ Z := fun hz => hj_nv ((hVZ_iff j).mpr ⟨hz, hm⟩)
      exact hnot ((hS_iff j).mpr ⟨hm, Finset.mem_sdiff.mpr ⟨hact, hnz⟩⟩)
    have hT0 : tilePortT T st (rep z.1) j = 0 :=
      tilePortT_eq_zero_of_mass_zero (Or.inr (le_antisymm (not_lt.mp hnm) (hpre.bounds j).1))
    rw [hT0, mul_zero]
  have hinj : Function.Injective (fun z : {z // z ∈ Z} => rep z.1) := fun a b h =>
    Subtype.ext (by have hs := congrArg (portSite T) h; dsimp only at hs; rwa [(hrep_VZ a.1 a.2).1, (hrep_VZ b.1 b.2).1] at hs)
  have hN : ∀ z : {z // z ∈ Z}, rep z.1 ∈ ballPorts T x := fun z =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [(hrep_VZ z.1 z.2).1]; exact hZ_ball z.1 z.2⟩
  have hVN : V_Z ⊆ ballPorts T x := fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ_ball _ ((hVZ_iff v).mp hv).1⟩
  have hlin1 : T.t ^ (Freedman.sPar / 2) * T.t ^ (Freedman.sPar / 2) = T.t ^ Freedman.sPar := by
    rw [← Real.rpow_add ht_pos]; congr 1; ring
  have hCrow1 : 4 * (2 * P.C_A ^ 2 * (C_pre + P.C_r) / (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2) ≤
      cascCrow P C_pre := by unfold cascCrow; linarith
  have hKs : 0 ≤ cascKs P := by unfold cascKs; positivity
  have hmcard : Fintype.card {z : {z // z ∈ Z} // z.1 ∈ mk} ≤ mk.card := by
    rw [← Fintype.card_coe mk]
    exact Fintype.card_le_of_injective (fun z => (⟨z.1.1, z.2⟩ : {z // z ∈ mk}))
      fun a b h => Subtype.ext (Subtype.ext (congrArg (fun y : {z // z ∈ mk} => y.1) h))
  have hfar : ∀ z ∈ Z, z ∈ mk → ∀ a ∈ S,
      ‖∑ j ∈ Finset.univ \ V_Z, (tilePortP T st j : ℂ) * star (tilePortT T st a j) *
        tilePortT T st (rep z) j‖ ≤ cascR P C_pre C_cross C_B * T.t ^ (Freedman.sPar / 2) :=
    fun z hz hzm a ha => by
      have ha2 := ((hS_iff a).mp ha).2
      have hgt : T.R0 < ResetGeom.torusLinfDist H.L (portSite T a) z := by
        have hsym_d : ResetGeom.torusLinfDist H.L (portSite T a) z = ResetGeom.torusLinfDist H.L z (portSite T a) := by
          unfold ResetGeom.torusLinfDist
          rw [ResetGeom.zmodDist_comm (portSite T a 0), ResetGeom.zmodDist_comm (portSite T a 1), ResetGeom.zmodDist_comm (portSite T a 2)]
        rw [hsym_d]; exact hdist z hzm (portSite T a) ha2
      refine (hward_Z z hz a).trans ?_
      have hG1 := (hG_bd.2.1 _ (Finset.mem_sdiff.mp ha2).1 _ (hZact z hz) hgt).trans
        (mul_le_mul_of_nonneg_left (hrpow _ (Freedman.sPar / 2)
          (by unfold Freedman.betaPar Freedman.uPar Freedman.sPar; norm_num))
          (div_nonneg hC_pos.le hcA.le))
      have hV1 := hVZ_t.trans (mul_le_mul_of_nonneg_left (hrpow _ (Freedman.sPar / 2)
        (by unfold Freedman.uPar Freedman.sPar; norm_num)) (by positivity : 0 ≤ 3 * C_B))
      have hle : C_pre / P.c_A ≤ (C_pre + P.C_r) / P.c_A :=
        div_le_div_of_nonneg_right (by linarith) hcA.le
      have h1 := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ht_pos.le (Freedman.sPar / 2))
      have h2 : ‖st.fullG (portSite T a) z‖ + ((V_Z.card : ℝ) + 1) * T.t ≤
          ((C_pre + P.C_r) / P.c_A + 3 * C_B) * T.t ^ (Freedman.sPar / 2) := by linarith
      refine (mul_le_mul_of_nonneg_left h2 hCcr.le).trans_eq ?_
      unfold cascR; ring
  have hopT := (hpre.op).2
  have key := cascade_mix (Port := PortIdx T) (ι := {z // z ∈ Z}) (fun z => z.1 ∈ mk)
    (tilePortT T st) hTsym (P := tilePortP T st) (t := T.t) (lam := H.lam) (g := T.t ^ Freedman.sPar)
    (Pm := P.C_r / P.c_A) (Cr := cascCrow P C_pre) (C8 := C_8)
    (C8' := C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2))
    (CT := 2 * (P.C_A / (P.q * P.c_r) + P.C_r))
    (CT' := 2 * (P.C_A / (P.q * P.c_r) + P.C_r) / Real.sqrt T.t) (Cc := C_casc) (Cf := C_pre ^ 2)
    (R := cascR P C_pre C_cross C_B) (Ks := cascKs P) (nB := C_B)
    (m := 2 * C_B * T.t ^ (-3 * Freedman.uPar)) ht_pos ht1 hlam_nn hlam1
    (Real.rpow_nonneg ht_pos.le _)
    (Real.rpow_le_one ht_pos.le ht1 (by unfold Freedman.sPar; norm_num))
    (hrpow _ _ (by unfold Freedman.sPar; norm_num))
    (fun j => by
      rw [abs_of_nonneg (hpre.bounds j).2.2.1]
      exact (hpre.bounds j).2.2.2.1)
    (by positivity) (by unfold cascCrow; have : 0 ≤ 2 * P.C_A ^ 2 * (C_pre + P.C_r) /
      (P.q * P.c_r * P.c_A) + 2 * P.C_r ^ 2 := by positivity
                        linarith)
    (by positivity)
    (by
      rw [mul_pow, hsqr]
      exact mul_le_mul_of_nonneg_left (hrpow _ _
        (by unfold Freedman.deltaPar Freedman.etaPar Freedman.sPar; norm_num)) (sq_nonneg _))
    (by positivity)
    (by rw [div_pow, Real.sq_sqrt ht_pos.le, div_mul_cancel₀ _ ht_pos.ne'])
    (sq_nonneg _) hKs hCB
    (one_le_mul_of_one_le_of_one_le (by linarith) hge1)
    (fun z => by
      rw [Finset.sum_congr rfl fun i _ => hFsym z i]
      exact (her.2.2.1 z).trans hCrow1)
    her.1 S (fun z => rep z.1) hinj (ballPorts T x) V_Z hN hVN
    (fun a ha z hz => by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hmkT a ((hS_iff a).mp ha).2 z.1 hz) 2
      refine h1.trans ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt ht_pos.le, hsqr]
      exact mul_le_mul_of_nonneg_left (hrpow _ _
        (by unfold Freedman.betaPar Freedman.uPar Freedman.sPar; norm_num)) (by positivity))
    C_port (fun z => hgram_Z z.1 z.2) (opNormLe_map_star _ hopT)
    (fun z z' => (pow_le_pow_left₀ (norm_nonneg _) (hC_any z z') 2).trans_eq
      (by rw [mul_pow, div_pow, Real.sq_sqrt ht_pos.le]))
    (fun z z' h => pow_le_pow_left₀ (norm_nonneg _) (hC_unm z z' (not_and_or.mp h)) 2)
    (fun z' a ha => by
      rw [hW_S_eq z' a]
      refine (hward_Z z'.1 z'.2 a).trans (mul_le_mul_of_nonneg_left (add_le_add
        (hG_bd.1 _ (Finset.mem_sdiff.mp ((hS_iff a).mp ha).2).1 _ (hZact z'.1 z'.2)) hVZ_t1) hCcr.le))
    (fun z' hz' a ha => by
      rw [hW_S_eq z' a]
      refine (pow_le_pow_left₀ (norm_nonneg _) (hfar z'.1 z'.2 hz' a ha) 2).trans_eq ?_
      rw [mul_pow, sq (T.t ^ (Freedman.sPar / 2)), hlin1])
    ((Nat.cast_le.mpr hmcard).trans hmk_card)
    (by
      rw [Fintype.card_coe]
      refine hZ_card.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    hVZ_card (fun a j => if a ∈ S ∧ j ∈ S then cascSchur T st V_Z a j else 0)
    (fun a ha j => ite_eq_right fun h => ha h.1)
    (fun a j => by
      split_ifs
      · unfold cascSchur cascKs
        rw [abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [← Finset.sum_coe_sort V_Z, Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [← Finset.sum_coe_sort V_Z, Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ => ?_
        have hPb : ∀ p, |tilePortP T st p| ≤ P.C_r / P.c_A := fun p => by
          rw [abs_of_nonneg (hpre.bounds p).2.2.1]
          exact (hpre.bounds p).2.2.2.1
        have h1 : |tilePortP T st a * tilePortP T st u.1 * F0 a u.1| ≤ (P.C_r / P.c_A) ^ 2 * F0 a u.1 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hF a u.1), sq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hPb a) (hPb u.1) (abs_nonneg _) (by positivity)) (hF _ _)
        have h2 : |tilePortP T st v.1 * tilePortP T st j * F0 v.1 j| ≤ (P.C_r / P.c_A) ^ 2 * F0 j v.1 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hF v.1 j), sq, hFsym j v.1]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hPb v.1) (hPb j) (abs_nonneg _) (by positivity)) (hF _ _)
        rw [abs_mul, abs_mul]
        refine (mul_le_mul (mul_le_mul h1 (hD_inv u v) (abs_nonneg _)
          (mul_nonneg (by positivity) (hF _ _))) h2 (abs_nonneg _)
          (mul_nonneg (mul_nonneg (by positivity) (hF _ _)) (by positivity))).trans_eq ?_
        change _ = _ * (F0 a u.1 * F0 j v.1)
        ring
      · rw [abs_zero]
        exact mul_nonneg hKs (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (hF _ _) (hF _ _))) f
  have hm7 : (2 * C_B * T.t ^ (-3 * Freedman.uPar)) ^ 7 =
      (2 * C_B) ^ 7 * T.t ^ (-21 * Freedman.uPar) := by
    rw [mul_pow, ← Real.rpow_natCast (T.t ^ _) 7, ← Real.rpow_mul ht_pos.le]
    congr 2; push_cast; ring
  rw [hm7] at key
  set K0 := cascK (P.C_r / P.c_A) (cascCrow P C_pre) C_8 (2 * (P.C_A / (P.q * P.c_r) + P.C_r)) C_casc
    (C_pre ^ 2) (cascR P C_pre C_cross C_B) (cascKs P) C_B with hK0
  have hK0n : 0 ≤ K0 := by
    have : 0 ≤ cascCrow P C_pre := by unfold cascCrow; positivity
    rw [hK0]; unfold cascK; positivity
  have hBb : 0 ≤ Bb := localEnergyB_nonneg hF _ f
  have hKeq : K = K0 * (2 * C_B) ^ 7 := rfl
  have h27 : (1 : ℝ) ≤ (2 * C_B) ^ 7 := one_le_pow₀ (by linarith)
  have hfin : ∀ X : ℝ, 0 ≤ X → M ≤ K0 * (H.lam ^ 2 / T.t * T.t ^ Freedman.sPar * X +
      (2 * C_B) ^ 7 * T.t ^ (-21 * Freedman.uPar) * Bb) →
      M ≤ K * (H.lam ^ 2 / T.t * T.t ^ Freedman.sPar * X + T.t ^ (-21 * Freedman.uPar) * Bb) :=
    fun X hX h => by
      refine h.trans ?_
      have h1 := mul_le_mul_of_nonneg_right h27 (show 0 ≤ K0 * (H.lam ^ 2 / T.t *
        T.t ^ Freedman.sPar * X) by positivity)
      rw [hKeq]; linarith
  refine ⟨fun hmk => hfin _ (edge_nonneg hF f _) (key.trans ?_), hfin Bb hBb (key.trans ?_)⟩
  · have himg : (Finset.univ.image fun z : {z : {z // z ∈ Z} // z.1 ∈ mk} => rep z.1.1) ⊆
        {bitPortOf T x hx_Q0} := Finset.image_subset_iff.mpr fun z _ => by
      have h1 : z.1.1 = x := Finset.mem_singleton.mp (hmk ▸ z.2 : z.1.1 ∈ ({x} : Finset _))
      rw [h1, hrep_x]; exact Finset.mem_singleton_self _
    refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      ((localEnergyB_mono hF himg f).trans_eq (localEnergyB_singleton _ _ _)) (by positivity))
      (by rw [mul_assoc])) hK0n
  · refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      (localEnergyB_mono hF (Finset.image_subset_iff.mpr fun i _ => hN i.1) f) (by positivity))
      (by rw [mul_assoc])) hK0n

end

end Anderson3D.GapALCasc
