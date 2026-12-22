import Anderson3D.GapCRowSmall
import Anderson3D.GapAReset2Lag2
import Anderson3D.GapAReset2Lag
import Anderson3D.GapCLegalNextCore

/-!
# Part C, rows after a commit, part 8: the non-form fields of `PreCommitCore`

`NonForm` lists the fields of `GapAReset2.PreCommitCore` other than the comparison forms and
`hTT_comm`. `CommitRows.nonForm` proves them for the committed state over any pair of buffers with the
additive room `kE * rootEps t`, `rootEps t = t^(s/2) log (2/t)`, with

* `θ₂ = 2 C_inv (lagC t^(s/2))`, `ψ₂ = 2 C_inv (psiC t^(3δ/10))`, `C_inv = C₀ log (2/t)`;
* the lag bounds `‖U‖ ≤ lagC t^(s/2)`, `B₊(U) ≤ psiC t^(3δ/10)` needed by `SecondResetInputs`.

`exists_margins` : the smallness conditions hold below a clock that depends on `NumEq`-constants only.
-/

namespace Anderson3D.GapCRow

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.ResetGeom Anderson3D.StageTrans Anderson3D.HeatExec Anderson3D.GapCLegal
open Anderson3D.GapAReset2 AndersonTools

noncomputable section

/-! ## 1. Constants -/

/-- Diagonal bound after the commit. -/
def mG (P : ScaleParams) (C_out : ℝ) : ℝ := diagC P + dC C_out
def cG (P : ScaleParams) (C_out : ℝ) : ℝ := Real.sqrt (mG P C_out / P.c_r)
def cRow (P : ScaleParams) (C_out : ℝ) : ℝ := max (1 / P.c_A) (mG P C_out)
/-- Lipschitz constant of `A`. -/
def lA (P : ScaleParams) : ℝ := 2 * P.M_aux + 2 * P.C_r + 1
/-- `θ₂ = thC · rootEps t`. -/
def thC (P : ScaleParams) (C_out C₀ : ℝ) : ℝ := 2 * C₀ * lagC P C_out
def psC (P : ScaleParams) (C_out C₀ : ℝ) : ℝ := 2 * C₀ * psiC P C_out
def c4 (P : ScaleParams) (C_out : ℝ) : ℝ :=
  P.C_A * Real.sqrt (4 * cG P C_out * cRow P C_out ^ 2 / P.c_r)
/-- **Displacement constant**: every buffer loses at most `kE · rootEps t`. -/
def kE (P : ScaleParams) (C_out C₀ : ℝ) : ℝ :=
  thC P C_out C₀ + lA P * thC P C_out C₀ + 2 * thC P C_out C₀ / P.c_r ^ 2 +
    (lA P / P.c_A * thC P C_out C₀ * (P.C_sp + 2 * (P.C_A * dC C_out)) + 2 * (P.C_A * dC C_out) +
      4 * P.C_A * cG P C_out * cRow P C_out * psC P C_out C₀)
/-- Constant of the shifted cap. -/
def kB (P : ScaleParams) (C_out C₀ C_D : ℝ) : ℝ :=
  2 * capC P C_out + (C_D * thC P C_out C₀ + (4 * (P.C_A + P.C_A) * lA P * cG P C_out ^ 2 +
    6 * P.C_A ^ 2 * cG P C_out ^ 2 / P.c_r) * thC P C_out C₀) / 2
/-- Constant of the fourth sum. -/
def kH (P : ScaleParams) (C_out C₀ : ℝ) : ℝ :=
  lA P / P.c_A * thC P C_out C₀ * (1 + 2 * (P.C_A * l4C C_out)) + 2 * (P.C_A * l4C C_out) +
    c4 P C_out * psC P C_out C₀
/-- Constant of the far spatial decay. -/
def farK (P : ScaleParams) : ℝ := P.C_A * (8 * 384 * 6 * 384 ^ 3) / P.c_r ^ 5

/-- **Smallness conditions**; `κ`, `ρ` are the caps before the commit. -/
structure Margins (P : ScaleParams) (C_out C₀ C_D κ ρ t : ℝ) : Prop where
  t4 : t ≤ 1 / 4
  x1 : rootEps t ≤ 1
  e1 : kE P C_out C₀ * rootEps t ≤ 1
  er : kE P C_out C₀ * rootEps t ≤ P.c_r / 4
  eA : kE P C_out C₀ * rootEps t ≤ P.c_A / 2
  b : ρ + kB P C_out C₀ C_D * rootEps t ≤ P.ρ_shift
  h : κ ^ (1 / 4 : ℝ) + kH P C_out C₀ * rootEps t ≤ (3 / 4 : ℝ) ^ (1 / 4 : ℝ)
  met : 4 * P.C_met * t ≤ 1
  far : farK P * t ≤ 1
  cr : t * P.C_r ≤ 1

/-! ## 2. The fields -/

/-- The fields of `PreCommitCore` about rows, coordinates and spatial decay. `S` is the committed
state, `P'` carries the output buffers. -/
structure NonForm (P' : ScaleParams) {L : ℕ} [NeZero L] (S : GlobalStageState L)
    (t c_r_pre C_r_pre A_min M_A M_A' M_G M_diag ρ_comm H_comm C_sp_comm θ₂ ψ₂ : ℝ) : Prop where
  hcr12 : t * (c_r_pre / 2) ≤ 12
  hMA' : 0 ≤ M_A'
  hMG : 0 ≤ M_G
  hMdiag : 0 ≤ M_diag
  hHcomm : 0 ≤ H_comm
  hCsp_comm : 0 ≤ C_sp_comm
  hθ0 : 0 ≤ θ₂
  hθ4 : θ₂ / c_r_pre ≤ 1 / 4
  hψ0 : 0 ≤ ψ₂
  hGdiag_comm : ∀ i ∈ S.activeSet, ‖S.fullRes i i‖ ≤ M_G
  hr_margin : P'.c_r ≤ c_r_pre - θ₂ ∧ C_r_pre + θ₂ ≤ P'.C_r
  hA_margin : let L_A := 2 * P'.M_aux + 2 * t * C_r_pre + t * θ₂
    L_A * θ₂ ≤ A_min / 2 ∧ P'.c_A ≤ A_min - L_A * θ₂ ∧ M_A + L_A * θ₂ ≤ M_A' ∧ M_A' ≤ P'.C_A
  hB_comm : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + S.activeK)) ρ_comm
  hB_margin : let L_A := 2 * P'.M_aux + 2 * t * C_r_pre + t * θ₂
    let C_G := Real.sqrt (M_G / c_r_pre)
    ρ_comm + (t * M_diag + (4 * (M_A + M_A') * L_A * C_G ^ 2 +
      6 * M_A ^ 2 * C_G ^ 2 / c_r_pre) * θ₂) / 2 ≤ P'.ρ_shift
  hH_in : ∀ i : {x // x ∈ S.activeSet}, S.activeRowFourthSum i ≤ H_comm
  hH_margin : let L_A := 2 * P'.M_aux + 2 * t * C_r_pre + t * θ₂
    let C_row := max (1 / A_min) M_G; let C_G := Real.sqrt (M_G / c_r_pre)
    let C_4 := M_A' * Real.sqrt (4 * C_G * C_row ^ 2 / c_r_pre)
    ((1 + (L_A / A_min) * θ₂) * H_comm ^ (1 / 4 : ℝ) + C_4 * t ^ (1 / 4 : ℝ) * ψ₂) ^ 4 ≤
      (3 / 4 : ℝ) * t ^ (1 + Freedman.deltaPar)
  hsp_comm : ∀ i ∈ S.activeSet, ∀ j ∈ S.activeSet, i ≠ j → S.activeOffDiagWnorm i j ≤
    C_sp_comm * (1 + (ResetGeom.torusLinfDist L i j : ℝ)) ^ (-Freedman.betaPar)
  hsp_near : let L_A := 2 * P'.M_aux + 2 * t * C_r_pre + t * θ₂
    let C_row := max (1 / A_min) M_G; let C_G := Real.sqrt (M_G / c_r_pre)
    (1 + (L_A / A_min) * θ₂) * C_sp_comm +
      4 * M_A' * C_G * C_row * t ^ (-3 * Freedman.betaPar) * ψ₂ ≤ P'.C_sp
  hmet_far : P'.C_met * t ^ (-(103 / 100 : ℝ)) ≤ (1 / 4 : ℝ) * t ^ (-3 : ℝ)
  hsp_far : M_A' * (4 / (t * (c_r_pre / 2))) * (384 / (c_r_pre * t)) *
    (6 / ((c_r_pre / 384) * t ^ (-2 : ℝ)) ^ 3) ≤ P'.C_sp

/-- The lag bound and the displacement bounds of the second reset. -/
def lagB (P : ScaleParams) (C_out t : ℝ) : ℝ := lagC P C_out * t ^ (Freedman.sPar / 2)
def bPlusB (P : ScaleParams) (C_out t : ℝ) : ℝ :=
  psiC P C_out * t ^ ((30 / 100 : ℝ) * Freedman.deltaPar)
def theta2 (P : ScaleParams) (C_out C₀ t : ℝ) : ℝ := 2 * resetCinv C₀ t * lagB P C_out t
def psi2 (P : ScaleParams) (C_out C₀ t : ℝ) : ℝ := 2 * resetCinv C₀ t * bPlusB P C_out t
/-- Fourth-sum bound after the commit. -/
def hComm (P : ScaleParams) (C_out κ t : ℝ) : ℝ :=
  (κ ^ (1 / 4 : ℝ) + P.C_A * l4C C_out * t ^ (Freedman.sPar / 2)) ^ 4 *
    t ^ (1 + Freedman.deltaPar)

section Scalars

variable {P : ScaleParams} {C_out C₀ t : ℝ}

lemma theta2_eq : theta2 P C_out C₀ t = thC P C_out C₀ * rootEps t := by
  unfold theta2 resetCinv lagB thC rootEps rootExp lagExp; ring

lemma mG_pos (h : 0 ≤ C_out) : 0 < mG P C_out := add_pos (diagC_pos P) (dC_pos h)

variable (ht : 0 < t) (ht1 : t ≤ 1) (hCo : 0 ≤ C_out) (hC₀ : 0 ≤ C₀)
include ht ht1 hCo hC₀

lemma psi2_nonneg : 0 ≤ psi2 P C_out C₀ t := by
  have h1 := psiC_nonneg P hCo
  have h2 := log_two_div_ge ht ht1
  have h3 : 0 ≤ Real.log (2 / t) := by linarith
  unfold psi2 resetCinv bPlusB; positivity

lemma psi2_near : t ^ (-3 * Freedman.betaPar) * psi2 P C_out C₀ t ≤ psC P C_out C₀ * rootEps t := by
  have h1 := psiC_nonneg P hCo
  have h2 : t ^ (-3 * Freedman.betaPar) * t ^ ((30 / 100 : ℝ) * Freedman.deltaPar) *
      Real.log (2 / t) ≤ rootEps t := by
    rw [← Real.rpow_add ht]
    exact rpow_mul_log_le_rootEps ht ht1
      (by unfold rootExp lagExp Freedman.sPar Freedman.betaPar Freedman.deltaPar; norm_num)
  calc _ = 2 * C₀ * psiC P C_out * (t ^ (-3 * Freedman.betaPar) *
        t ^ ((30 / 100 : ℝ) * Freedman.deltaPar) * Real.log (2 / t)) := by
        unfold psi2 resetCinv bPlusB; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

lemma psi2_quarter : t ^ (1 / 4 : ℝ) * psi2 P C_out C₀ t ≤
    psC P C_out C₀ * rootEps t * t ^ ((1 + Freedman.deltaPar) / 4) := by
  have h1 := psiC_nonneg P hCo
  have h2 : t ^ ((5 / 100 : ℝ) * Freedman.deltaPar) * Real.log (2 / t) ≤ rootEps t :=
    rpow_mul_log_le_rootEps ht ht1
      (by unfold rootExp lagExp Freedman.sPar Freedman.deltaPar; norm_num)
  have h3 : t ^ (1 / 4 : ℝ) * t ^ ((30 / 100 : ℝ) * Freedman.deltaPar) =
      t ^ ((5 / 100 : ℝ) * Freedman.deltaPar) * t ^ ((1 + Freedman.deltaPar) / 4) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
  calc _ = 2 * C₀ * psiC P C_out * (t ^ (1 / 4 : ℝ) * t ^ ((30 / 100 : ℝ) * Freedman.deltaPar)) *
        Real.log (2 / t) := by unfold psi2 resetCinv bPlusB; ring
    _ = 2 * C₀ * psiC P C_out * (t ^ ((5 / 100 : ℝ) * Freedman.deltaPar) * Real.log (2 / t)) *
        t ^ ((1 + Freedman.deltaPar) / 4) := by rw [h3]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity))
        (Real.rpow_nonneg ht.le _)

end Scalars

namespace CommitRows

variable {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool}
  {st : GlobalStageState H.L} {V F : Finset (Torus3D H.L)} {leaf : Torus3D H.L → Prop} {C_out : ℝ}

set_option maxHeartbeats 1600000 in
/-- **The non-form fields of `PreCommitCore`**, with the lag bounds of the second reset. -/
theorem nonForm (R : CommitRows P H η st V F leaf C_out) {Bm Bo : StageBuffers P H}
    (hOm : StageBuffersOrd Bm) (hOo : StageBuffersOrd Bo) {k : ℕ} (hb : BufferedLegal P H Bm k η st) {C₀ C_D κ ρ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC_D : 0 ≤ C_D) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 3 / 4)
    (hroom : Buf0.RoomGE Bm k Bo k (kE P C_out C₀ * rootEps st.t))
    (hB : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + st.activeK)) ρ)
    (hH : ∀ i : {x // x ∈ st.activeSet},
      st.activeRowFourthSum i ≤ κ * st.t ^ (1 + Freedman.deltaPar))
    (M : Margins P C_out C₀ C_D κ ρ st.t) :
    NonForm (bufP Bo hOo k) (cst P.σ η st V F) st.t (Bm.c_r k) (Bm.C_r k) (Bm.c_A k) (Bm.C_A k)
        (Bo.C_A k) (mG P C_out) (C_D * theta2 P C_out C₀ st.t)
        (ρ + capC P C_out * st.t ^ (Freedman.sPar / 2)) (hComm P C_out κ st.t)
        (Bm.C_sp k + P.C_A * dC C_out * st.t ^ (Freedman.sPar / 2)) (theta2 P C_out C₀ st.t)
        (psi2 P C_out C₀ st.t) ∧
      ‖fun i : {x // x ∈ (cst P.σ η st V F).activeSet} => (cst P.σ η st V F).siteU i.1‖ ≤
        lagB P C_out st.t ∧
      ResetGeom.ResetParams.weightedBPlus (cst P.σ η st V F).activeF st.t
        (fun i : {x // x ∈ (cst P.σ η st V F).activeSet} => (cst P.σ η st V F).siteU i.1) ≤
        bPlusB P C_out st.t ∧
      theta2 P C_out C₀ st.t ≤ kE P C_out C₀ * rootEps st.t ∧
      (2 * Bo.M_aux k + 2 * st.t * Bm.C_r k + st.t * theta2 P C_out C₀ st.t) *
        theta2 P C_out C₀ st.t ≤ kE P C_out C₀ * rootEps st.t ∧
      2 * theta2 P C_out C₀ st.t / Bm.c_r k ^ 2 ≤ kE P C_out C₀ * rootEps st.t := by
  have ht := R.t_pos
  have ht1 := R.t_le1
  have hCo := R.C_out_nn
  set t := st.t with htdef
  set X := rootEps t with hX
  have hX0 : 0 < X := rootEps_pos ht ht1
  have hX1 : X ≤ 1 := M.x1
  set x := t ^ (Freedman.sPar / 2) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg ht.le _
  have hxX : x ≤ 2 * X := rpow_le_two_rootEps ht ht1 (e := Freedman.sPar / 2) le_rfl
  -- constants
  have hcr := P.hcr_pos
  have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := hcr.trans_le P.hcr_le
  have hCA : 0 < P.C_A := hcA.trans_le P.hcA_le
  have hMx := P.hMaux_pos
  have hCsp : 0 < P.C_sp := by linarith [P.hCsp_ge1]
  have hd : 0 < dC C_out := dC_pos hCo
  have hlag := lagC_nonneg P hCo
  have hps := psiC_nonneg P hCo
  have hcap := capC_nonneg P hCo
  have hl4 := l4C_nonneg hCo
  have hmG : 0 < mG P C_out := mG_pos hCo
  have hcG : 0 ≤ cG P C_out := Real.sqrt_nonneg _
  have hcR : 0 < cRow P C_out := lt_max_of_lt_right hmG
  have hlA : 0 < lA P := by unfold lA; positivity
  have hth : 0 ≤ thC P C_out C₀ := by unfold thC; positivity
  have hpsc : 0 ≤ psC P C_out C₀ := by unfold psC; positivity
  have hc4 : 0 ≤ c4 P C_out := by unfold c4; positivity
  -- pieces of `kE`
  set E := kE P C_out C₀ * X with hE
  have q1 : 0 ≤ thC P C_out C₀ * X := by positivity
  have q2 : 0 ≤ lA P * thC P C_out C₀ * X := by positivity
  have q3 : 0 ≤ 2 * thC P C_out C₀ / P.c_r ^ 2 * X := by positivity
  have q4 : 0 ≤ (lA P / P.c_A * thC P C_out C₀ * (P.C_sp + 2 * (P.C_A * dC C_out)) +
      2 * (P.C_A * dC C_out) + 4 * P.C_A * cG P C_out * cRow P C_out * psC P C_out C₀) * X := by
    positivity
  have hEeq : E = thC P C_out C₀ * X + lA P * thC P C_out C₀ * X +
      2 * thC P C_out C₀ / P.c_r ^ 2 * X +
      (lA P / P.c_A * thC P C_out C₀ * (P.C_sp + 2 * (P.C_A * dC C_out)) +
        2 * (P.C_A * dC C_out) + 4 * P.C_A * cG P C_out * cRow P C_out * psC P C_out C₀) * X := by
    rw [hE]; unfold kE; ring
  have hE0 : 0 ≤ E := by rw [hEeq]; positivity
  -- buffers
  have b1 := Bm.hc_r k
  have b2 := Bm.hC_r k
  have b3 := Bm.hc_A k
  have b4 := Bm.hC_A k
  have b5 := Bm.hC_sp k
  have b6 := Bo.hM_aux k
  have b7 := Bo.hC_A k
  have cp : 0 < Bm.c_r k := hcr.trans_le b1
  have Ap : 0 < Bm.c_A k := hcA.trans_le b3
  have hOoM := hOo.M_aux_pos k
  have hBoA : 0 ≤ Bo.C_A k := (P.hcA_pos.trans_le (Bo.hc_A k)).le.trans (hOo.A_le k)
  -- displacement
  set θ := theta2 P C_out C₀ t with hθdef
  have hθX : θ = thC P C_out C₀ * X := theta2_eq
  have hθ0 : 0 ≤ θ := by rw [hθX]; exact q1
  have hθE : θ ≤ E := by rw [hθX, hEeq]; linarith
  have hθ1 : θ ≤ 1 := hθE.trans M.e1
  set ψ := psi2 P C_out C₀ t with hψdef
  have hψ0 : 0 ≤ ψ := psi2_nonneg ht ht1 hCo hC₀
  set LA := 2 * Bo.M_aux k + 2 * t * Bm.C_r k + t * θ with hLA
  have hLAle : LA ≤ lA P := by
    have h1 : t * Bm.C_r k ≤ P.C_r := by
      calc t * Bm.C_r k ≤ t * P.C_r := mul_le_mul_of_nonneg_left b2 ht.le
        _ ≤ 1 * P.C_r := mul_le_mul_of_nonneg_right ht1 hCr.le
        _ = _ := one_mul _
    have h2 : t * θ ≤ 1 := (mul_le_of_le_one_left hθ0 ht1).trans hθ1
    rw [hLA]; unfold lA; linarith
  have hCr0 : 0 < Bm.C_r k := cp.trans_le (hOm.r_le k)
  have hLA0 : 0 ≤ LA := by rw [hLA]; positivity
  have hLθ : LA * θ ≤ lA P * thC P C_out C₀ * X := by
    calc LA * θ ≤ lA P * θ := mul_le_mul_of_nonneg_right hLAle hθ0
      _ = _ := by rw [hθX]; ring
  have hLθE : LA * θ ≤ E := by rw [hEeq]; linarith
  have hratio : LA / Bm.c_A k * θ ≤ lA P / P.c_A * thC P C_out C₀ * X := by
    calc LA / Bm.c_A k * θ = LA * θ / Bm.c_A k := by ring
      _ ≤ lA P * thC P C_out C₀ * X / Bm.c_A k := div_le_div_of_nonneg_right hLθ Ap.le
      _ ≤ lA P * thC P C_out C₀ * X / P.c_A := div_le_div_of_nonneg_left q2 hcA b3
      _ = _ := by ring
  have hκθ : 2 * θ / Bm.c_r k ^ 2 ≤ E := by
    have h1 : 2 * θ / Bm.c_r k ^ 2 ≤ 2 * θ / P.c_r ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hcr.le b1 2)
    refine h1.trans ?_
    have h2 : 2 * θ / P.c_r ^ 2 = 2 * thC P C_out C₀ / P.c_r ^ 2 * X := by rw [hθX]; ring
    rw [h2, hEeq]; linarith
  have hGsq : mG P C_out / Bm.c_r k ≤ mG P C_out / P.c_r :=
    div_le_div_of_nonneg_left hmG.le hcr b1
  set CG := Real.sqrt (mG P C_out / Bm.c_r k) with hCGdef
  have hCG0 : 0 ≤ CG := Real.sqrt_nonneg _
  have hCG : CG ≤ cG P C_out := Real.sqrt_le_sqrt hGsq
  set CW := max (1 / Bm.c_A k) (mG P C_out) with hCWdef
  have hCW0 : 0 ≤ CW := hmG.le.trans (le_max_right _ _)
  have hCW : CW ≤ cRow P C_out :=
    max_le_max (one_div_le_one_div_of_le hcA b3) le_rfl
  -- roots of the fourth sums
  set κr := κ ^ (1 / 4 : ℝ) with hκr
  have hκr0 : 0 ≤ κr := Real.rpow_nonneg hκ0 _
  have hκr1 : κr ≤ 1 := Real.rpow_le_one hκ0 (by linarith) (by norm_num)
  set y := t ^ ((1 + Freedman.deltaPar) / 4) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg ht.le _
  have hy4 : y ^ 4 = t ^ (1 + Freedman.deltaPar) := by
    rw [hy, ← Real.rpow_natCast (_ ^ _) 4, ← Real.rpow_mul ht.le]; congr 1; push_cast; ring
  set g := P.C_A * l4C C_out with hg
  have hg0 : 0 ≤ g := by positivity
  have hgx : g * x ≤ 2 * g * X :=
    (mul_le_mul_of_nonneg_left hxX hg0).trans (le_of_eq (by ring))
  set a := lA P / P.c_A * thC P C_out C₀ with ha
  have ha0 : 0 ≤ a := by positivity
  have hkH : kH P C_out C₀ * X = a * (1 + 2 * g) * X + 2 * g * X + c4 P C_out * psC P C_out C₀ * X := by
    unfold kH; ring
  have hc4X : 0 ≤ c4 P C_out * psC P C_out C₀ * X := by positivity
  have hq34 : ((3 / 4 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 3 / 4 := by
    rw [← Real.rpow_natCast (_ ^ _) 4, ← Real.rpow_mul (by norm_num)]; norm_num
  have hsm : (κr + P.C_A * l4C C_out * x) ^ 4 ≤ 2 := by
    have h1 : κr + g * x ≤ (3 / 4 : ℝ) ^ (1 / 4 : ℝ) := by
      have := M.h
      have h2 : 0 ≤ a * (1 + 2 * g) * X := by positivity
      linarith
    calc _ ≤ ((3 / 4 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ ≤ 2 := by rw [hq34]; norm_num
  obtain ⟨f1, f2, f3⟩ := R.fields_basic hκ0 hB hH hsm
  have hbP := R.bPlus_commit f3
  have hBs : 0 ≤ Bm.C_sp k := by linarith [hOm.C_sp_ge1 k]
  have hBsC : Bm.C_sp k ≤ P.C_sp := Bm.hC_sp k
  have hBmA : 0 ≤ Bm.C_A k := Ap.le.trans (hOm.A_le k)
  have hz : 0 ≤ P.C_A * dC C_out := by positivity
  have hzx : P.C_A * dC C_out * x ≤ 2 * (P.C_A * dC C_out) * X :=
    (mul_le_mul_of_nonneg_left hxX hz).trans (le_of_eq (by ring))
  have hc4' : Bo.C_A k * Real.sqrt (4 * CG * CW ^ 2 / Bm.c_r k) ≤ c4 P C_out := by
    unfold c4
    refine mul_le_mul b7 (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) hCA.le
    gcongr
  have hroot : hComm P C_out κ t ^ (1 / 4 : ℝ) = (κr + g * x) * y := by
    have h1 : hComm P C_out κ t = ((κr + g * x) * y) ^ 4 := by
      rw [mul_pow, hy4]; rfl
    rw [h1, ← Real.rpow_natCast (_ * _) 4, ← Real.rpow_mul (by positivity)]
    norm_num
  refine ⟨{
    hcr12 := ?_
    hMA' := hBoA
    hMG := hmG.le
    hMdiag := by positivity
    hHcomm := by unfold hComm; positivity
    hCsp_comm := by positivity
    hθ0 := hθ0
    hθ4 := ?_
    hψ0 := hψ0
    hGdiag_comm := fun i hi => R.post_diag_le hi
    hr_margin := ?_
    hA_margin := ?_
    hB_comm := f1
    hB_margin := ?_
    hH_in := f2
    hH_margin := ?_
    hsp_comm := fun i hi j hj hij => R.spatial_commit (fun i hi j hj hij => hb.spatial_buf i hi j hj hij)
      hBs hi hj hij
    hsp_near := ?_
    hmet_far := ?_
    hsp_far := ?_ }, ?_, hbP, hθE, hLθE, hκθ⟩
  · have h1 := mul_le_mul_of_nonneg_left ((hOm.r_le k).trans b2) ht.le
    have := M.cr
    linarith
  · rw [div_le_iff₀ cp]; have := M.er; linarith
  · exact ⟨by change Bo.c_r k ≤ _; linarith [hroom.c_r], by change _ ≤ Bo.C_r k; linarith [hroom.C_r]⟩
  · refine ⟨?_, ?_, ?_, le_rfl⟩
    · change LA * θ ≤ _; have := M.eA; linarith
    · change Bo.c_A k ≤ Bm.c_A k - LA * θ; linarith [hroom.c_A]
    · change Bm.C_A k + LA * θ ≤ Bo.C_A k; linarith [hroom.C_A]
  · change ρ + capC P C_out * x + (t * (C_D * θ) + (4 * (Bm.C_A k + Bo.C_A k) * LA * CG ^ 2 +
      6 * Bm.C_A k ^ 2 * CG ^ 2 / Bm.c_r k) * θ) / 2 ≤ P.ρ_shift
    have h1 : capC P C_out * x ≤ 2 * capC P C_out * X :=
      (mul_le_mul_of_nonneg_left hxX hcap).trans (le_of_eq (by ring))
    have h2 : t * (C_D * θ) ≤ C_D * θ := mul_le_of_le_one_left (by positivity) ht1
    have h3 : 4 * (Bm.C_A k + Bo.C_A k) * LA * CG ^ 2 + 6 * Bm.C_A k ^ 2 * CG ^ 2 / Bm.c_r k ≤
        4 * (P.C_A + P.C_A) * lA P * cG P C_out ^ 2 + 6 * P.C_A ^ 2 * cG P C_out ^ 2 / P.c_r := by
      gcongr
    have h4 := mul_le_mul_of_nonneg_right h3 hθ0
    have h5 : kB P C_out C₀ C_D * X = 2 * capC P C_out * X + (C_D * θ +
        (4 * (P.C_A + P.C_A) * lA P * cG P C_out ^ 2 + 6 * P.C_A ^ 2 * cG P C_out ^ 2 / P.c_r) * θ) / 2 := by
      rw [hθX]; unfold kB; ring
    have := M.b
    linarith
  · change ((1 + LA / Bm.c_A k * θ) * hComm P C_out κ t ^ (1 / 4 : ℝ) +
      Bo.C_A k * Real.sqrt (4 * CG * CW ^ 2 / Bm.c_r k) * t ^ (1 / 4 : ℝ) * ψ) ^ 4 ≤ _
    have h1 : Bo.C_A k * Real.sqrt (4 * CG * CW ^ 2 / Bm.c_r k) * t ^ (1 / 4 : ℝ) * ψ ≤
        c4 P C_out * psC P C_out C₀ * X * y := by
      rw [mul_assoc]
      calc _ ≤ c4 P C_out * (psC P C_out C₀ * X * y) :=
            mul_le_mul hc4' (psi2_quarter ht ht1 hCo hC₀) (by positivity) hc4
        _ = _ := by ring
    have h2 : (1 + LA / Bm.c_A k * θ) * ((κr + g * x) * y) ≤ (1 + a * X) * (κr + 2 * g * X) * y := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hy0
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h3 : (1 + a * X) * (κr + 2 * g * X) ≤ κr + 2 * g * X + a * (1 + 2 * g) * X := by
      have e1 : a * X * κr ≤ a * X := mul_le_of_le_one_right (by positivity) hκr1
      have e2 : a * X * (2 * g) * X ≤ a * X * (2 * g) := mul_le_of_le_one_right (by positivity) hX1
      have e3 : (1 + a * X) * (κr + 2 * g * X) = κr + 2 * g * X + a * X * κr + a * X * (2 * g) * X := by
        ring
      have e4 : a * (1 + 2 * g) * X = a * X + a * X * (2 * g) := by ring
      rw [e3, e4]; linarith
    have h4 := mul_le_mul_of_nonneg_right h3 hy0
    have h5 : (κr + kH P C_out C₀ * X) * y ≤ (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * y :=
      mul_le_mul_of_nonneg_right M.h hy0
    have hLR : 0 ≤ LA / Bm.c_A k * θ := by positivity
    rw [hroot]
    calc _ ≤ ((3 / 4 : ℝ) ^ (1 / 4 : ℝ) * y) ^ 4 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 4
          rw [hkH] at h5
          linarith
      _ = _ := by rw [mul_pow, hq34, hy4]
  · change (1 + LA / Bm.c_A k * θ) * (Bm.C_sp k + P.C_A * dC C_out * x) +
      4 * Bo.C_A k * CG * CW * t ^ (-3 * Freedman.betaPar) * ψ ≤ Bo.C_sp k
    have h1 : 4 * Bo.C_A k * CG * CW * t ^ (-3 * Freedman.betaPar) * ψ ≤
        4 * P.C_A * cG P C_out * cRow P C_out * (psC P C_out C₀ * X) := by
      rw [mul_assoc]
      have e1 : 4 * Bo.C_A k * CG * CW ≤ 4 * P.C_A * cG P C_out * cRow P C_out := by gcongr
      exact mul_le_mul e1 (psi2_near ht ht1 hCo hC₀) (by positivity) (by positivity)
    have hzx1 : P.C_A * dC C_out * x ≤ 2 * (P.C_A * dC C_out) :=
      hzx.trans (mul_le_of_le_one_right (by positivity) hX1)
    have h2 : LA / Bm.c_A k * θ * (Bm.C_sp k + P.C_A * dC C_out * x) ≤
        a * X * (P.C_sp + 2 * (P.C_A * dC C_out)) :=
      mul_le_mul hratio (by linarith) (by positivity) (by positivity)
    have h3 := hroom.C_sp
    have h4 : E = thC P C_out C₀ * X + lA P * thC P C_out C₀ * X +
        2 * thC P C_out C₀ / P.c_r ^ 2 * X + (a * X * (P.C_sp + 2 * (P.C_A * dC C_out)) +
        2 * (P.C_A * dC C_out) * X +
        4 * P.C_A * cG P C_out * cRow P C_out * (psC P C_out C₀ * X)) := by
      rw [hEeq]; ring
    linarith
  · change P.C_met * _ ≤ _
    have h1 : t ^ (-(103 / 100 : ℝ)) ≤ t * t ^ (-3 : ℝ) := by
      rw [mul_comm, ← Real.rpow_add_one ht.ne']
      exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 P.hCmet_pos.le
    have h3 := mul_le_mul_of_nonneg_right M.met (Real.rpow_nonneg ht.le (-3 : ℝ))
    linarith
  · change _ ≤ Bo.C_sp k
    have hinv : t ^ (-2 : ℝ) = 1 / t ^ 2 := by
      rw [Real.rpow_neg ht.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    have h1 : Bo.C_A k * (4 / (t * (Bm.c_r k / 2))) * (384 / (Bm.c_r k * t)) *
        (6 / ((Bm.c_r k / 384) * t ^ (-2 : ℝ)) ^ 3) =
        Bo.C_A k * (8 * 384 * 6 * 384 ^ 3) / Bm.c_r k ^ 5 * t ^ 4 := by
      rw [hinv]; field_simp; ring
    rw [h1]
    calc _ ≤ farK P * t ^ 4 := by unfold farK; gcongr
      _ = farK P * t * t ^ 3 := by ring
      _ ≤ 1 := (mul_le_of_le_one_left (by positivity) M.far).trans (pow_le_one₀ ht.le ht1)
      _ ≤ _ := hOo.C_sp_ge1 k
  · refine (pi_norm_le_iff_of_nonneg (by unfold lagB; positivity)).2 fun i => R.lag_le i.2

end CommitRows

/-! ## 3. The clock threshold -/

/-- `P` has the same numeric constants as `P₀` (the disorder `σ`, the band and `q` may differ). -/
structure NumEq (P₀ P : ScaleParams) : Prop where
  c_r : P.c_r = P₀.c_r
  C_r : P.C_r = P₀.C_r
  c_A : P.c_A = P₀.c_A
  C_A : P.C_A = P₀.C_A
  M_aux : P.M_aux = P₀.M_aux
  C_sp : P.C_sp = P₀.C_sp
  C_met : P.C_met = P₀.C_met
  ρ_shift : P.ρ_shift = P₀.ρ_shift

lemma NumEq.refl (P : ScaleParams) : NumEq P P := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `rootEps t` is eventually below any positive number. -/
lemma exists_rootEps_le {c : ℝ} (hc : 0 < c) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 4 ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → rootEps t ≤ c := by
  have hr := rootExp_pos
  have hK := Buf0.logConst_pos hr
  have hy : 0 < c / Buf0.logConst rootExp := by positivity
  refine ⟨min (1 / 4) ((c / Buf0.logConst rootExp) ^ (rootExp / 2)⁻¹), by positivity,
    min_le_left _ _, fun t ht htt => ?_⟩
  have h1 := Buf0.rpow_mul_log_le (α := rootExp) ht (by positivity : 0 < rootExp / 2)
  rw [show rootExp - rootExp / 2 = rootExp / 2 by ring] at h1
  have h2 := Real.rpow_le_rpow ht.le (htt.trans (min_le_right _ _)) (by positivity : 0 ≤ rootExp / 2)
  rw [← Real.rpow_mul hy.le, inv_mul_cancel₀ (by positivity), Real.rpow_one, le_div_iff₀ hK] at h2
  refine h1.trans ?_
  change Buf0.logConst rootExp * _ ≤ c
  linarith

/-- **The smallness conditions hold below a uniform clock.** `t₀` depends on the numeric constants
only. -/
theorem exists_margins (P₀ : ScaleParams) {C_out C₀ C_D κ ρ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < 3 / 4)
    (hρ : ρ < P₀.ρ_shift) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 4 ∧ ∀ P : ScaleParams, NumEq P₀ P → ∀ t : ℝ, 0 < t → t ≤ t₀ →
      Margins P C_out C₀ C_D κ ρ t := by
  have hcr := P₀.hcr_pos
  have hcA := P₀.hcA_pos
  have hgap : 0 < (3 / 4 : ℝ) ^ (1 / 4 : ℝ) - κ ^ (1 / 4 : ℝ) :=
    sub_pos.2 (Real.rpow_lt_rpow hκ0 hκ (by norm_num))
  have hρ0 : 0 < P₀.ρ_shift - ρ := sub_pos.2 hρ
  -- one constant and one gap for all conditions
  let K : ℝ := 1 + |kE P₀ C_out C₀| + |kB P₀ C_out C₀ C_D| + |kH P₀ C_out C₀|
  let m : ℝ := min 1 (min (P₀.c_r / 4) (min (P₀.c_A / 2) (min (P₀.ρ_shift - ρ)
    ((3 / 4 : ℝ) ^ (1 / 4 : ℝ) - κ ^ (1 / 4 : ℝ)))))
  have hK : 0 < K := by positivity
  have hm : 0 < m := by simp only [m, lt_min_iff]; exact ⟨one_pos, by linarith, by linarith, hρ0, hgap⟩
  obtain ⟨t₁, ht₁, ht₁4, h₁⟩ := exists_rootEps_le (div_pos hm hK)
  let D : ℝ := 1 + 4 * P₀.C_met + |farK P₀| + P₀.C_r
  have hD : 0 < D := by have := P₀.hCmet_pos; have := hcr.trans_le P₀.hcr_le; positivity
  refine ⟨min t₁ (1 / D), by positivity, (min_le_left _ _).trans ht₁4, fun P N t ht htt => ?_⟩
  have hX := h₁ t ht (htt.trans (min_le_left _ _))
  have hX0 := rootEps_pos ht ((htt.trans (min_le_left _ _)).trans (ht₁4.trans (by norm_num)))
  rw [le_div_iff₀ hK] at hX
  have hDt : t * D ≤ 1 := (le_div_iff₀ hD).1 (htt.trans (min_le_right _ _))
  have hm1 := le_refl m
  conv at hm1 => rhs; simp only [m]
  simp only [le_min_iff] at hm1
  obtain ⟨m1, m2, m3, m4, m5⟩ := hm1
  have hk : ∀ k : ℝ, |k| ≤ K → k * rootEps t ≤ m := fun k h =>
    (mul_le_mul_of_nonneg_right ((le_abs_self k).trans h) hX0.le).trans (by linarith)
  have a1 := abs_nonneg (kE P₀ C_out C₀)
  have a2 := abs_nonneg (kB P₀ C_out C₀ C_D)
  have a3 := abs_nonneg (kH P₀ C_out C₀)
  have hkE := hk (kE P₀ C_out C₀) (by simp only [K]; linarith)
  have hkB := hk (kB P₀ C_out C₀ C_D) (by simp only [K]; linarith)
  have hkH := hk (kH P₀ C_out C₀) (by simp only [K]; linarith)
  have hk1 := hk 1 (by simp only [K, abs_one]; linarith)
  have hd : ∀ k : ℝ, k ≤ D → k * t ≤ 1 := fun k h =>
    (mul_le_mul_of_nonneg_right h ht.le).trans (by linarith)
  have b1 := P₀.hCmet_pos.le
  have b2 := abs_nonneg (farK P₀)
  have b3 := (hcr.trans_le P₀.hcr_le).le
  have eE : kE P C_out C₀ = kE P₀ C_out C₀ := by
    simp only [kE, thC, lA, cG, cRow, mG, psC, psiC, defC, lagC, fC, diagC, N.c_r, N.C_r, N.c_A, N.C_A,
      N.M_aux, N.C_sp]
  have eB : kB P C_out C₀ C_D = kB P₀ C_out C₀ C_D := by
    simp only [kB, capC, wC, rowB, thC, lA, cG, mG, lagC, diagC, N.c_r, N.C_r, N.c_A, N.C_A, N.M_aux]
  have eH : kH P C_out C₀ = kH P₀ C_out C₀ := by
    simp only [kH, c4, thC, lA, cG, cRow, mG, psC, psiC, defC, lagC, fC, diagC, N.c_r, N.C_r, N.c_A,
      N.C_A, N.M_aux]
  have eF : farK P = farK P₀ := by simp only [farK, N.c_r, N.C_A]
  exact {
    t4 := (htt.trans (min_le_left _ _)).trans ht₁4
    x1 := by linarith
    e1 := by rw [eE]; linarith
    er := by rw [eE, N.c_r]; linarith
    eA := by rw [eE, N.c_A]; linarith
    b := by rw [eB, N.ρ_shift]; linarith
    h := by rw [eH]; linarith
    met := by rw [N.C_met]; exact hd _ (by simp only [D]; linarith)
    far := by rw [eF]; exact hd _ (by simp only [D]; linarith [le_abs_self (farK P₀)])
    cr := by rw [N.C_r, mul_comm]; exact hd _ (by simp only [D]; linarith) }

end

end Anderson3D.GapCRow
