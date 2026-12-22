import Anderson3D.GapALStepK
import Anderson3D.GapAPassUCasc
import Anderson3D.GapAPassUWard
import Anderson3D.GapALCascSum
import Anderson3D.GapALCascForm

/-!
# Part A, channel `L`: the cascades of the run

This is the only file of the cascade part that uses the run. `casc_facts` turns one reversal of the
run into the prestate data `CascOut`, with the probabilities of a reversal and of the event of the
second order. `casc_var` and `casc_step` are the fields `var` and `step` of `CascBd`;
`casc_inputs_unif` gives the inputs with constants and thresholds that depend on `fld P` only.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.GapAL Anderson3D.GapALCasc Anderson3D.GapAUniform
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- The recorded increment of a cascade is the graph Laplacian of `cascWeight`. -/
theorem localLIncrement_eq_cascWeight {T : TileConfig P H s l} {st preNext : TileExecState P H T}
    {Z : Finset (Torus3D H.L)} {V_Z S : Finset (PortIdx T)} {rep : Torus3D H.L → PortIdx T}
    {C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ}
    (hG : st.fullGᵀ = st.fullG) (hCsym : ∀ z z' : {z // z ∈ Z}, C_port z' z = C_port z z')
    (hS : ∀ u : PortIdx T, u ∈ S ↔ 0 < tilePortMass2 T preNext u ∧ u ∉ V_Z)
    (hP_eq : ∀ u : PortIdx T, 0 < tilePortMass2 T preNext u → u ∉ V_Z → tilePortP T preNext u = tilePortP T st u)
    (hT_eq : ∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
      tilePortT T preNext a b - tilePortT T st a b =
        -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b)
    (hD_inv :
      let w0 : PortIdx T → PortIdx T → ℝ := fun a b => tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
      let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v => TrialUpdates.graphLaplacian w0 u.1 v.1
      MD * MD⁻¹ = 1) :
    localLIncrement T st preNext V_Z = rieszLMat T (cascWeight T st Z rep C_port V_Z S) ∧
      ∀ a b, cascWeight T st Z rep C_port V_Z S b a = cascWeight T st Z rep C_port V_Z S a b := by
  classical
  have h := localLIncrement_cascade_wDiff_eq hG hCsym hP_eq hT_eq hD_inv
  dsimp only at h
  have hw : ∀ a b, cascWeight T st Z rep C_port V_Z S a b =
      if 0 < tilePortMass2 T preNext a ∧ 0 < tilePortMass2 T preNext b ∧ a ∉ V_Z ∧ b ∉ V_Z then
        tilePortP T st a * tilePortP T st b * (-2 * (star (tilePortT T st a b) *
          cascS T st Z rep C_port a b).re + ‖cascS T st Z rep C_port a b‖ ^ 2) +
        cascSchur T st V_Z a b
      else 0 := by
    intro a b
    have hiff : (a ∈ S ∧ b ∈ S) ↔ (0 < tilePortMass2 T preNext a ∧ 0 < tilePortMass2 T preNext b ∧
        a ∉ V_Z ∧ b ∉ V_Z) := by rw [hS a, hS b]; tauto
    unfold cascWeight
    by_cases hc : a ∈ S ∧ b ∈ S
    · simp only [ite_eq_left hc, ite_eq_left (hiff.mp hc)]; ring
    · simp only [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h)), add_zero]
  rw [show cascWeight T st Z rep C_port V_Z S = _ from funext fun a => funext fun b => hw a b]
  exact h

/-- The conclusion of `cascade_port_bounds_u` at one state. -/
def CascPortAt (T : TileConfig P H s l) (st : TileExecState P H T) (B_cap : ℕ) (C_pre C_B C_casc : ℝ) :
    Prop :=
    T.isLate = true → 1 ≤ s → T.allAux = false →
    ∀ {x : Torus3D H.L} {ω' : TileOmega P H T},
      x ∈ st.remSlots → x ∈ st.curSt.activeSet → (st.curSt.site x).kind = .coupled →
      x ∈ T.Q_tile → (hx_Q0 : x ∈ T.Q_0) →
      (∀ z ∈ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x).marked,
        ∀ i ∈ st.curSt.activeSet \ (bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign ω') x).queried,
          T.R0 < ResetGeom.torusLinfDist H.L z i) →
      let elig := st.curSt.activeSet \ st.curSt.pendingSet
      let finSign := omegaFinalSign T st.savedSign ω'
      let cs := bfsCascade T.B_cap T.R0 elig st.savedSign finSign x
      cs.aborted = false →
      let Z := cs.queried
      let dZ : Torus3D H.L → ℂ := fun z =>
        if z ∈ Z then ((P.σ * Anderson3D.signVal (finSign z) : ℝ) : ℂ) - tilePhysDiag T st z else 0
      let siteNew : Torus3D H.L → SiteData := fun i =>
        if i ∈ Z then { (st.curSt.site i) with kind := .terminal, a := P.σ * Anderson3D.signVal (finSign i), clockIdx := H.m }
        else st.curSt.site i
      let V_Z : Finset (PortIdx T) := Finset.univ.filter fun p : PortIdx T => portSite T p ∈ Z ∧ 0 < tilePortMass2 T st p
      ∀ (preNext : TileExecState P H T),
        preNext.curSt = { st.curSt with site := siteNew } →
        preNext.portMass = (fun i => if i ∈ Z then 0 else st.portMass i) →
        preNext.sqrtA = st.sqrtA →
        preNext.fullG = woodburyUpdateRes st.fullG Z dZ →
        (∀ i : Torus3D H.L, i ≠ x → (i ∈ preNext.remSlots ↔ i ∈ st.remSlots)) →
        ∃ (rep : Torus3D H.L → PortIdx T) (C_port : {z // z ∈ Z} → {z // z ∈ Z} → ℂ),
          (x ∈ Z ∧ Z ⊆ st.curSt.activeSet ∧ Z ⊆ T.Q_0 ∧ cs.marked ⊆ Z ∧ cs.marked.card ≤ B_cap ∧
            (Z.card : ℝ) ≤ C_B * T.t ^ (-3 * Freedman.uPar) ∧ (V_Z.card : ℝ) ≤ 2 * C_B * T.t ^ (-3 * Freedman.uPar)) ∧
          (rep x = bitPortOf T x hx_Q0 ∧ ∀ z ∈ Z, portSite T (rep z) = z ∧ rep z ∈ V_Z) ∧
          ((∀ u : PortIdx T, (0 < tilePortMass2 T preNext u ∧ u ∉ V_Z) ↔ (0 < tilePortMass2 T st u ∧ portSite T u ∈ st.curSt.activeSet \ Z)) ∧
           (∀ u : PortIdx T, 0 < tilePortMass2 T preNext u → u ∉ V_Z →
             tilePortMass2 T preNext u = tilePortMass2 T st u ∧ tilePortP T preNext u = tilePortP T st u) ∧
           (∀ a b : PortIdx T, 0 < tilePortMass2 T preNext a → 0 < tilePortMass2 T preNext b → a ∉ V_Z → b ∉ V_Z →
             tilePortT T preNext a b - tilePortT T st a b =
               -∑ z : {z // z ∈ Z}, ∑ z' : {z // z ∈ Z}, C_port z z' * tilePortT T st a (rep z.1) * tilePortT T st (rep z'.1) b) ∧
            preNext.fullGᵀ = preNext.fullG ∧
            (∀ z z' : {z // z ∈ Z}, C_port z' z = C_port z z')) ∧
          ((∀ z z' : {z // z ∈ Z}, ‖C_port z z'‖ ≤ C_casc * (H.lam / Real.sqrt T.t)) ∧
           (∀ z z' : {z // z ∈ Z}, (z.1 ∉ cs.marked ∨ z'.1 ∉ cs.marked) → ‖C_port z z'‖ ≤ C_casc) ∧
           ((cs.marked = {x} ∧ finSign x = !(st.savedSign x) ∧ ∀ z ∈ Z, z ≠ x → finSign z = st.savedSign z) →
             ∀ hxZ : x ∈ Z,
               let Δt := (coupledSlotUpdate P H s (st.curSt.site x) (st.savedSign x) true).2.2.1
               let c_id_true : ℂ := ((Δt : ℂ) / (1 + (Δt : ℂ) * tileDiagU T st x)) / ((Real.sqrt (P.w * T.t) : ℝ) : ℂ)
               ‖C_port ⟨x, hxZ⟩ ⟨x, hxZ⟩ - c_id_true‖ ≤ C_casc * (Z.card : ℝ))) ∧
          ((∀ u : PortIdx T, portSite T u ∈ st.curSt.activeSet \ Z → ∀ z ∈ cs.marked,
              ‖tilePortT T st u (rep z)‖ ≤ C_pre * Real.sqrt T.t * T.t ^ (Freedman.betaPar * Freedman.uPar)) ∧
           (let MK : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℂ := 1 - Matrix.of fun u v : {v // v ∈ V_Z} => TrialUpdates.entryK (tilePortT T st) u.1 v.1
            MK * MK⁻¹ = 1 ∧ ∀ a b : {v // v ∈ V_Z}, ‖MK⁻¹ a b‖ ≤ 2) ∧
           (let w0 : PortIdx T → PortIdx T → ℝ := fun a b => tilePortP T st a * tilePortP T st b * TrialUpdates.entryF (tilePortT T st) a b
            let MD : Matrix {v // v ∈ V_Z} {v // v ∈ V_Z} ℝ := fun u v : {v // v ∈ V_Z} => TrialUpdates.graphLaplacian w0 u.1 v.1
            let P_min := Real.sqrt (min P.q P.w) * (P.c_r / P.C_A)
            MD * MD⁻¹ = 1 ∧ ∀ a b : {v // v ∈ V_Z}, |MD⁻¹ a b| ≤ 4 / P_min ^ 2))

/-- The conclusion of `port_ward_local_u` at one state. -/
def CascWardAt (T : TileConfig P H s l) (st : TileExecState P H T) (C_cross : ℝ) : Prop :=
  ∀ p : PortIdx T, 0 < tilePortMass2 T st p →
    (∀ y : Torus3D H.L, y ∉ T.Q_0 → (1 / 2 : ℝ) * T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L (portSite T p) y : ℝ)) →
    ∀ (u : PortIdx T) (V_del : Finset (PortIdx T)),
      ‖∑ q ∈ Finset.univ \ V_del, (tilePortP T st q : ℂ) * star (tilePortT T st u q) * tilePortT T st p q‖ ≤
        C_cross * (‖st.fullG (portSite T u) (portSite T p)‖ + ((V_del.card : ℝ) + 1) * T.t)

/-- The conclusion of `portT_weighted_gram_u` at one state. -/
def CascGramAt (T : TileConfig P H s l) (st : TileExecState P H T) (C_8 : ℝ) : Prop :=
  ∀ p : PortIdx T, Traces.OpNormLe
    (Matrix.diagonal (fun i => tilePortT T st i p) * (tilePortT T st).map (starRingEnd ℂ))
    (C_8 * T.t ^ ((Freedman.deltaPar / 2 + Freedman.etaPar) / 2))

/-- Event of the second order at a reversal of `x`: a second flip at `x` or a flip nearby. -/
def CascE2 (T : TileConfig P H s l) (st : TileExecState P H T) (x : Torus3D H.L)
    (ω : TileOmega P H T) : Prop :=
  omegaNextFlip T ω x = true ∧ (omegaFinalSign T st.savedSign ω x = st.savedSign x ∨
    ∃ z ∈ st.curSt.activeSet, z ≠ x ∧ ResetGeom.torusLinfDist H.L x z ≤ (T.B_cap + 1) * T.R0 ∧
      omegaFinalSign T st.savedSign ω z ≠ st.savedSign z)

variable [PassFam]

/-- The port bounds of the cascade estimates hold under the prestate condition. -/
theorem portPre_of_cond {T : TileConfig P H s l} {A_pass C_pre : ℝ} {st : TileExecState P H T}
    (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre st) (ht1 : T.t ≤ 1) : PortPre T st C_pre where
  hC_ge1 := hpre.hC_ge1
  hGsym := hpre.hGsym
  bounds := tilePrestate_portP_bounds hpre
  ent := tilePrestate_portT_entry_row_fourth hpre ht1
  G_le := tilePrestate_G_norm_le hpre ht1
  op := tilePrestate_portT_opNormLe hpre ht1
  pos := (tilePrestate_portP_pos_of_T_ne hpre).2.2.1

section Run

variable (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool)
  (A_pass : ℝ) (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T)
  (hns : (runTilePrefix T st0 initSign A_pass k ω).stopped = false)

set_option maxHeartbeats 1600000 in
open Classical in
/-- **One reversal of the run**: its probability, the probability of the event of the second order,
and the outcome in terms of the prestate. -/
theorem casc_facts {B_cap : ℕ} {C_pre C_8 C_cross C_B0 C_casc0 C_B C_casc : ℝ}
    (hCB1 : 1 ≤ C_B) (hCB_ge0 : C_B0 ≤ C_B) (hCB_geB : (B_cap : ℝ) ≤ C_B)
    (hCB_ge3 : (4 * (B_cap : ℝ) + 5) ^ 3 ≤ C_B) (hCc_ge0 : C_casc0 ≤ C_casc)
    (hB_le : T.B_cap ≤ B_cap) (ht1 : T.t ≤ 1)
    (ht_q0 : T.t ≤ (1 / (12 * ((B_cap : ℝ) + 1))) ^ (1 / (5 - Freedman.uPar)))
    (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hward : CascWardAt T (runTilePrefix T st0 initSign A_pass k ω) C_cross)
    (hgram : CascGramAt T (runTilePrefix T st0 initSign A_pass k ω) C_8)
    (hport : CascPortAt T (runTilePrefix T st0 initSign A_pass k ω) B_cap C_pre C_B0 C_casc0)
    (idx : Fin (T.numSlots - k))
    (hL : LateC T (runTilePrefix T st0 initSign A_pass k ω) (slotX T st0 initSign A_pass k hk ω hns idx))
    (ξ : Bool) :
    let st := runTilePrefix T st0 initSign A_pass k ω
    let x := slotX T st0 initSign A_pass k hk ω hns idx
    let W := fun u : RestU T st0 initSign A_pass k hk ω => stepOverride T st0 initSign A_pass k hk ω idx ξ u
    let wt := fun u : RestU T st0 initSign A_pass k hk ω => ∏ c, (tileP T).margin c.1 (u c)
    (∑ u, (if RevAt T st x (W u) then wt u else 0) ≤ 2 * T.t / H.lam ^ 2) ∧
    (∑ u, (if CascE2 T st x (W u) then wt u else 0) ≤
      8 * C_B * T.t ^ (-3 * Freedman.uPar) * (T.t / H.lam ^ 2) ^ 2) ∧
    ∀ u, RevAt T st x (W u) →
      CascOut T st x (slotX_mem T st0 initSign A_pass k hk ω hns idx).2.2 C_pre C_8 C_cross C_B C_casc
        (cId T st x true) (CascE2 T st x (W u)) (dLN T st0 initSign A_pass k (W u)) := by
  intro st x W wt
  have ht_pos := T.t_pos
  obtain ⟨hkc, ha_f, hlate, hs1⟩ := hL
  obtain ⟨hx_rem, hx_tile, hx_Q0⟩ := slotX_mem T st0 initSign A_pass k hk ω hns idx
  have hx_act : x ∈ st.curSt.activeSet :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hkc]; decide⟩
  have hpr := (rest_prob_phys0_and_late_E2 T st0 initSign A_pass k hk ω hns idx ξ hx_rem hx_act).2
    hlate hs1
  have hE1 := rest_prob_E1_eq T st0 initSign A_pass k hk ω hns idx ξ hx_rem hx_act
  have hlam0 : 0 ≤ H.lam := (Real.rpow_nonneg ht_pos.le _).trans (of_decide_eq_true hlate : _ < H.lam).le
  have hrev : ∀ ω', RevAt T st x ω' ↔ omegaNextFlip T ω' x = true := fun ω' =>
    ⟨fun h => h.2, fun h => ⟨⟨hkc, ha_f, hlate, hs1⟩, h⟩⟩
  refine ⟨?_, ?_, fun u hr => ?_⟩
  · simp only [hrev]
    exact hE1.trans_le hpr.1
  · have hb := ballN_le ht1 hB_le hCB_ge3
    have hge3 : (1 : ℝ) ≤ T.t ^ (-3 * Freedman.uPar) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht1 (by unfold Freedman.uPar; norm_num)
    have hball : (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) + 1 ≤
        2 * C_B * T.t ^ (-3 * Freedman.uPar) := by
      have h1 : (((2 * ((T.B_cap + 1) * T.R0) + 1) ^ 3 : ℕ) : ℝ) = ballN T := by
        unfold ballN ballR; push_cast; rfl
      rw [h1]
      nlinarith only [hb, hge3, hCB1]
    refine le_trans (le_of_eq ?_) (hpr.2.1.trans ?_)
    · exact Finset.sum_congr rfl fun u _ => if_congr Iff.rfl rfl rfl
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hball
      (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg (T.t / H.lam ^ 2))]
  · have hnf : omegaNextFlip T (W u) x = true := hr.2
    have hrev_br := ((tile_step_increment_cases T st0 initSign A_pass k hk ω).2 hns idx ξ u).2.2.2.2
      hkc ha_f hlate hs1 hnf
    have hgood := hpr.2.2 (W u) hnf
    set cs := bfsCascade T.B_cap T.R0 (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign
      (omegaFinalSign T st.savedSign (W u)) x
    cases hab : cs.aborted
    · right
      obtain ⟨preN, h1, h2, h3, h4, h5, _, hLeq⟩ := hrev_br.2 hab
      have hdist := bfsCascade_marked_dist_survivor T st0 initSign A_pass k ω x hx_rem hkc _ hab
      obtain ⟨rep, C_port, ⟨hxZ, _, _, _, hmk_c, hZc, hVZc⟩, ⟨hrepx, hrepV⟩,
          ⟨hsurv, hPeq, hTeq, _, hCsym⟩, ⟨hCany, hCunm, hCx⟩, ⟨hmkT, _, hDinv⟩⟩ :=
        hport hlate hs1 ha_f hx_rem hx_act hkc hx_tile hx_Q0 hdist hab preN h1 h2 h3 h4 h5
      have hbi := bfsCascade_invariants T.B_cap T.R0 (le_trans (by norm_num) T.hB_ge)
        (st.curSt.activeSet \ st.curSt.pendingSet) st.savedSign (omegaFinalSign T st.savedSign (W u)) x
      set V_Z := Finset.univ.filter fun p : PortIdx T => portSite T p ∈ cs.queried ∧ 0 < tilePortMass2 T st p
      set S := Finset.univ.filter fun u : PortIdx T => 0 < tilePortMass2 T preN u ∧ u ∉ V_Z
      have hS : ∀ v : PortIdx T, v ∈ S ↔ (0 < tilePortMass2 T preN v ∧ v ∉ V_Z) := fun v =>
        Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
      have hloc := localLIncrement_eq_cascWeight (S := S) hpre.hGsym hCsym hS
        (fun u hu1 hu2 => (hPeq u hu1 hu2).2) hTeq hDinv.1
      have hdata : CascData T st x hx_Q0 C_pre C_8 C_cross C_B C_casc cs.marked cs.queried V_Z S rep C_port :=
        { x_mem := hxZ
          ball := hbi.2.1
          mk_card := (Nat.cast_le.mpr hmk_c).trans hCB_geB
          Z_card := hZc.trans (mul_le_mul_of_nonneg_right hCB_ge0 (Real.rpow_nonneg ht_pos.le _))
          VZ_card := hVZc.trans (by
            nlinarith only [hCB_ge0, Real.rpow_nonneg ht_pos.le (-3 * Freedman.uPar)])
          rep_x := hrepx
          rep_VZ := hrepV
          S_iff := fun u' => (hS u').trans (hsurv u')
          VZ_iff := fun u' => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
          C_any := fun z z' => (hCany z z').trans (mul_le_mul_of_nonneg_right hCc_ge0
            (div_nonneg hlam0 (Real.sqrt_nonneg _)))
          C_unm := fun z z' hor => (hCunm z z' hor).trans hCc_ge0
          dist := hdist
          mkT := hmkT
          ward := fun z hz u' => by
            have hrz := hrepV z hz
            have hp_pos' : 0 < tilePortMass2 T st (rep z) := (Finset.mem_filter.mp hrz.2).2.2
            have hbuf_z : ∀ y : Torus3D H.L, y ∉ T.Q_0 →
                (1 / 2 : ℝ) * T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L (portSite T (rep z)) y : ℝ) :=
              fun y hy => by
                rw [hrz.1]
                exact tile_ball_Q0_half_buffer hpre hB_le ht1 ht_q0 hx_tile (hbi.2.1 z hz) y hy
            simpa [hrz.1] using hward (rep z) hp_pos' hbuf_z u' V_Z
          gram := fun z _ => hgram (rep z)
          D_inv := hDinv.2
          w_symm := hloc.2 }
      refine ⟨cs.marked, cs.queried, V_Z, S, rep, C_port, hdata, ?_, fun hne => ?_⟩
      · rw [dLN_eq, ← convN_rieszLMat]
        exact congrArg (convN T) (hLeq.trans hloc.1)
      · obtain ⟨_, hmk, hfx, hfz⟩ := hgood hne
        refine ⟨hmk, (hCx ⟨hmk, hfx, hfz⟩ hxZ).trans ?_⟩
        exact mul_le_mul_of_nonneg_right hCc_ge0 (Nat.cast_nonneg _)
    · left
      refine ⟨by_contra fun hne => ?_, ?_⟩
      · have h1 := (hgood hne).1
        rw [hab] at h1; exact absurd h1 (by decide)
      · rw [dLN_eq, (hrev_br.1 hab).2, convN_zero]

/-- The slots of a step have distinct sites. -/
lemma slotX_inj : Function.Injective (slotX T st0 initSign A_pass k hk ω hns) := fun i j h =>
  slotP_inj T st0 initSign A_pass k hk ω hns (by unfold slotP; congr 1)

open Classical in
/-- **The field `var` of `CascBd`.** -/
theorem casc_var {B_cap : ℕ} {C_pre C_8 C_cross C_B0 C_casc0 C_B C_casc : ℝ}
    (hC_pre : 1 ≤ C_pre) (hC8 : 0 < C_8) (hCcr : 0 < C_cross) (hCc : 1 ≤ C_casc)
    (hCB1 : 1 ≤ C_B) (hCB_ge0 : C_B0 ≤ C_B) (hCB_geB : (B_cap : ℝ) ≤ C_B)
    (hCB_ge3 : (4 * (B_cap : ℝ) + 5) ^ 3 ≤ C_B) (hCc_ge0 : C_casc0 ≤ C_casc)
    (hB_le : T.B_cap ≤ B_cap) (ht1 : T.t ≤ 1) (hlam1 : H.lam ≤ 1)
    (ht_q0 : T.t ≤ (1 / (12 * ((B_cap : ℝ) + 1))) ^ (1 / (5 - Freedman.uPar)))
    (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hbr : BroadN T C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hward : CascWardAt T (runTilePrefix T st0 initSign A_pass k ω) C_cross)
    (hgram : CascGramAt T (runTilePrefix T st0 initSign A_pass k ω) C_8)
    (hport : CascPortAt T (runTilePrefix T st0 initSign A_pass k ω) B_cap C_pre C_B0 C_casc0)
    (ξ : Bool) (b : PortIdx T → ℂ) :
    ∑ idx : Fin (T.numSlots - k), ∑ u : RestU T st0 initSign A_pass k hk ω,
      (∏ c, (tileP T).margin c.1 (u c)) *
        (if RevAt T (runTilePrefix T st0 initSign A_pass k ω) (slotX T st0 initSign A_pass k hk ω hns idx)
            (stepOverride T st0 initSign A_pass k hk ω idx ξ u) then
          Traces.vecNormSq (dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u) *ᵥ b)
        else 0) ≤ cVarC P C_pre C_8 C_cross C_B C_casc * T.t ^ Freedman.sPar * Traces.vecNormSq b := by
  have hpp := portPre_of_cond hpre ht1
  refine casc_slot_sum_le hpp hbr ht1 hB_le hCB1 hCB_ge3 (slotX T st0 initSign A_pass k hk ω hns)
    (slotX_inj T st0 initSign A_pass k hk ω hns)
    (fun idx => (slotX_mem T st0 initSign A_pass k hk ω hns idx).2.2) b _ fun idx => ?_
  by_cases hL : LateC T (runTilePrefix T st0 initSign A_pass k ω) (slotX T st0 initSign A_pass k hk ω hns idx)
  · obtain ⟨h1, h2, h3⟩ := casc_facts T st0 initSign A_pass k hk ω hns hCB1 hCB_ge0 hCB_geB hCB_ge3
      hCc_ge0 hB_le ht1 ht_q0 hpre hward hgram hport idx hL ξ
    exact casc_avg_sq_le hC_pre hC8 hCcr hCB1 hCc hpp ht1 hlam1 hL.2.2.1 _ _
      (fun u => Finset.prod_nonneg fun c _ => (tileP T).margin_nonneg c.1 (u c)) _ _ h1 h2 _ _ h3 b
  · have h0 : ∀ ω', ¬ RevAt T (runTilePrefix T st0 initSign A_pass k ω)
        (slotX T st0 initSign A_pass k hk ω hns idx) ω' := fun ω' h => hL h.1
    simp only [h0, ite_false, mul_zero, Finset.sum_const_zero]
    have hF : ∀ i j, 0 ≤ TrialUpdates.entryF (tilePortT T (runTilePrefix T st0 initSign A_pass k ω)) i j :=
      fun _ _ => sq_nonneg _
    exact mul_nonneg (cCascV_nonneg (by linarith) (by linarith))
      (add_nonneg (mul_nonneg (Real.rpow_nonneg T.t_pos.le _) (edge_nonneg hF _ _))
        (mul_nonneg (Real.rpow_nonneg T.t_pos.le _) (localEnergyB_nonneg hF _ _)))

open Classical in
/-- **The field `step` of `CascBd`.** -/
theorem casc_step {B_cap : ℕ} {C_pre C_8 C_cross C_B0 C_casc0 C_B C_casc : ℝ}
    (hC_pre : 1 ≤ C_pre) (hCc : 1 ≤ C_casc)
    (hCB1 : 1 ≤ C_B) (hCB_ge0 : C_B0 ≤ C_B) (hCB_geB : (B_cap : ℝ) ≤ C_B)
    (hCB_ge3 : (4 * (B_cap : ℝ) + 5) ^ 3 ≤ C_B) (hCc_ge0 : C_casc0 ≤ C_casc)
    (hB_le : T.B_cap ≤ B_cap) (ht1 : T.t ≤ 1) (hlam1 : H.lam ≤ 1)
    (ht_q0 : T.t ≤ (1 / (12 * ((B_cap : ℝ) + 1))) ^ (1 / (5 - Freedman.uPar)))
    (hpre : TilePrestateCondKI P H T (KP T) A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hbr : BroadN T C_pre (runTilePrefix T st0 initSign A_pass k ω))
    (hward : CascWardAt T (runTilePrefix T st0 initSign A_pass k ω) C_cross)
    (hgram : CascGramAt T (runTilePrefix T st0 initSign A_pass k ω) C_8)
    (hport : CascPortAt T (runTilePrefix T st0 initSign A_pass k ω) B_cap C_pre C_B0 C_casc0)
    (idx : Fin (T.numSlots - k)) (ξ : Bool) (u : RestU T st0 initSign A_pass k hk ω)
    (hr : RevAt T (runTilePrefix T st0 initSign A_pass k ω) (slotX T st0 initSign A_pass k hk ω hns idx)
      (stepOverride T st0 initSign A_pass k hk ω idx ξ u)) :
    (dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u))ᴴ =
        dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u) ∧
      ‖dLN T st0 initSign A_pass k (stepOverride T st0 initSign A_pass k hk ω idx ξ u)‖ ≤
        cStepC P C_pre C_B C_casc * T.t ^ Freedman.sPar := by
  have h3 := (casc_facts T st0 initSign A_pass k hk ω hns hCB1 hCB_ge0 hCB_geB hCB_ge3
    hCc_ge0 hB_le ht1 ht_q0 hpre hward hgram hport idx hr.1 ξ).2.2 u hr
  have hlam0 : 0 ≤ H.lam :=
    (Real.rpow_nonneg T.t_pos.le _).trans (of_decide_eq_true hr.1.2.2.1 : _ < H.lam).le
  exact casc_out_step hC_pre hCB1 hCc (portPre_of_cond hpre ht1) hbr ht1 hlam0 hlam1 h3

end Run

/-- Coefficient and divisor of a late coupled slot, at one state. -/
def CascSlotAt (T : TileConfig P H s l) (st : TileExecState P H T) (C_c : ℝ) : Prop :=
  ∀ {x : Torus3D H.L}, x ∈ st.remSlots → x ∈ st.curSt.activeSet → x ∈ T.Q_tile → (hx_Q0 : x ∈ T.Q_0) →
    (st.curSt.site x).kind = .coupled → T.allAux = false →
    ‖cId T st x true‖ ≤ C_c * (H.lam / Real.sqrt T.t) ∧
      |tilePortP T st (bitPortOf T x hx_Q0) ^ 2 / slotD T st (bitPortOf T x hx_Q0)| ≤ 2

omit [PassFam] in
/-- **Inputs of the cascade estimates**, with constants and thresholds that are functions of `fld P`. -/
theorem casc_inputs_unif (B_cap : ℕ) (hB : 100 ≤ B_cap) (C_pre A_pass : ℝ) (hC_pre : 1 ≤ C_pre)
    (hA_pass : 1 ≤ A_pass) :
    ∃ gB0 gC0 gB gC g8 gX gt gl : Fld → ℝ, ∀ P : ScaleParams,
      (gB0 (fld P) ≤ gB (fld P) ∧ gC0 (fld P) ≤ gC (fld P) ∧ 1 ≤ gB (fld P) ∧ (B_cap : ℝ) ≤ gB (fld P) ∧
        (4 * (B_cap : ℝ) + 5) ^ 3 ≤ gB (fld P) ∧ 1 ≤ gC (fld P) ∧ 0 < g8 (fld P) ∧ 0 < gX (fld P) ∧
        0 < gt (fld P) ∧ gt (fld P) ≤ 1 / 2 ∧ 0 < gl (fld P) ∧ gl (fld P) ≤ 1) ∧
      ∀ [PassFam] {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l) (st : TileExecState P H T),
        T.B_cap ≤ B_cap → T.t ≤ gt (fld P) → H.lam ≤ gl (fld P) → TilePrestateCondKI P H T (KP T) A_pass C_pre st →
        T.t ≤ (1 / (12 * ((B_cap : ℝ) + 1))) ^ (1 / (5 - Freedman.uPar)) ∧
        CascWardAt T st (gX (fld P)) ∧ CascGramAt T st (g8 (fld P)) ∧
        CascPortAt T st B_cap C_pre (gB0 (fld P)) (gC0 (fld P)) ∧ CascSlotAt T st (gC (fld P)) := by
  obtain ⟨_, w1, w2, hw⟩ := port_ward_local_u C_pre hC_pre
  obtain ⟨g8, hg⟩ := portT_weighted_gram_u C_pre hC_pre
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, hc⟩ := single_slot_c_moments_u C_pre hC_pre
  obtain ⟨p0, p1, p2, p3, hp⟩ := cascade_port_bounds_u B_cap hB C_pre A_pass hC_pre hA_pass
  let tq : ℝ := (1 / (12 * ((B_cap : ℝ) + 1))) ^ (1 / (5 - Freedman.uPar))
  have htq : 0 < tq := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨p0, p1, fun x => max (p0 x) (max 1 (max (B_cap : ℝ) ((4 * (B_cap : ℝ) + 5) ^ 3))),
    fun x => max (p1 x) (max 1 (c4 x)), g8, w1, fun x => min (c5 x) (min (p2 x) (min (w2 x) tq)),
    fun x => min (c6 x) (p3 x), fun P => ?_⟩
  obtain ⟨_, _, _, ⟨_, rfl, rfl⟩, _, hX, htw, _, hward⟩ := hw P
  obtain ⟨_, rfl, h8, hgram⟩ := hg P
  obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, rfl, rfl, rfl⟩, _, _, _, _, _, htc, htc2, hlc, hlc1, hslot⟩ := hc P
  obtain ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, _, _, htp, _, hlp, _, hport⟩ := hp P
  refine ⟨⟨le_max_left _ _, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    (le_max_left _ _).trans (le_max_right _ _), h8, hX,
    lt_min htc (lt_min htp (lt_min htw htq)), (min_le_left _ _).trans htc2, lt_min hlc hlp,
    (min_le_left _ _).trans hlc1⟩, ?_⟩
  intro _ H s l T st hB_le ht hlam hpre
  have ht_c := ht.trans (min_le_left _ _)
  have ht_p := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_w := ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht_q := ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hl_c := hlam.trans (min_le_left _ _)
  have hl_p := hlam.trans (min_le_right _ _)
  refine ⟨ht_q, fun p hp hbuf u Vd => (hward hpre ht_w p hp hbuf).2 u Vd,
    fun p => (hgram hpre ((ht_c.trans htc2).trans (by norm_num)) p).2,
    fun hlat hs1 ha => hport hpre hB_le ht_p hl_p hlat hs1 ha, ?_⟩
  intro x hxr hxa hxt hx0 hk ha
  have h := hslot hpre ht_c hl_c hxr hxa hxt hx0
  refine ⟨((h.2.2.2 ⟨hk, ha⟩).2.2.1 true).trans ?_, h.2.1.2.2.2⟩
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
    (div_nonneg (Real.sqrt_nonneg _ : 0 ≤ H.lam) (Real.sqrt_nonneg _))

end

end Anderson3D.OrdinaryTile.GapAPass
