import Anderson3D.GapB5

/-!
# Part B, section 7a: Stop P1 cannot fire off `concreteBranchFail`

Deterministic discharge of the live pair cap `(P1)` (`checkP1`) on the prospective mid-step
state `richStepMid`, off the probability event `concreteBranchFail ctx a`
(one tail bound for each weighted entry of `G` on `K × K`).

Route: telescoping `RichTraceInv.hG_tel` + exact identification of the weighted increment with
the `concreteRawPair` channel martingale, its compensator (`he5_step_pointwise`,
`he5_prim_cs_sums`), omitted nearby reversals (`he5_nearby_rev_steps_card_le`), nearby late
primary steps (`he5_near_prim_card_le`), and the extra-step caps
(`richRun_counters_ok_of_not_fail`).

No `sorry`, no custom axioms.
-/

namespace Anderson3D.HeatExec

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.ResetGeom
open Anderson3D.HeatScores
open Anderson3D.HeatDynamics
open Anderson3D.AdaptiveHeat
open AndersonTools
open AndersonTools.Freedman
open AndersonTools.Replay
open AndersonTools.Traces

noncomputable section

section GapB7a

variable {L : ℕ} [NeZero L] (ctx : HeatExecCtx L)

/-- Weighted pair step value at prestate `r`, pivot `c`, reply `s`. -/
def b7PairVal (r : RichHeatState ctx) (i j : {w // w ∈ ctx.D.inp.Q})
    (c : {w // w ∈ ctx.D.extCoords}) (s : Bool) : ℂ :=
  (((1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar : ℝ) : ℂ) *
    ((projBranchState ctx r).stepCoeff c s / (Real.sqrt ctx.D.inp.t : ℂ)) *
    r.liveRow ctx i (extInQ ctx.D c) * r.liveRow ctx j (extInQ ctx.D c)

/-- One increment of the centered pair martingale of `concreteRawPair`. -/
def b7MartInc (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i j : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : ℂ :=
  match (mkConcreteHeatProc ctx a).nextCoord ((mkConcreteHeatProc ctx a).run m ω) with
  | none => 0
  | some c => concreteRawPair ctx a i j ((mkConcreteHeatProc ctx a).run m ω) (ω c) -
      ∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * concreteRawPair ctx a i j ((mkConcreteHeatProc ctx a).run m ω) s

lemma b7_mart_eq_sum (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i j : {w // w ∈ ctx.D.inp.Q}) (n : ℕ) :
    (mkConcreteHeatProc ctx a).centeredMartVec ctx.P_ext
      (fun st s (_ : Unit) => concreteRawPair ctx a i j st s) n ω () =
      ∑ m ∈ Finset.range n, b7MartInc ctx a ω i j m := by
  rw [he5_centeredMartVec_eq_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold b7MartInc AdaptiveQueryProcess.stepMeanVec
  cases (mkConcreteHeatProc ctx a).nextCoord ((mkConcreteHeatProc ctx a).run m ω) with
  | none => rfl
  | some c => rfl

lemma b7_nextCoord_run (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} {m : ℕ} {c : {w // w ∈ ctx.D.extCoords}}
    (hact : (richRun ctx a m ω).status = .active) (hc : (richRun ctx a m ω).nextPivot = some c) :
    (mkConcreteHeatProc ctx a).nextCoord ((mkConcreteHeatProc ctx a).run m ω) = some c := by
  rw [concreteProc_nextCoord_eq, ite_eq_left hact, hc]

lemma b7_rawPair_run (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} {m : ℕ} {c : {w // w ∈ ctx.D.extCoords}}
    (hact : (richRun ctx a m ω).status = .active) (hc : (richRun ctx a m ω).nextPivot = some c)
    {i j : {w // w ∈ ctx.D.inp.Q}} (hi : i.1 ∈ heatNearSet ctx.D.inp) (hj : j.1 ∈ heatNearSet ctx.D.inp)
    (s : Bool) :
    concreteRawPair ctx a i j ((mkConcreteHeatProc ctx a).run m ω) s =
      if (richRun ctx a m ω).isExtra = false ∧ HeatBranchState.omitNearRev ctx.D i.1 c s = false ∧
          HeatBranchState.omitNearRev ctx.D j.1 c s = false then
        b7PairVal ctx (richRun ctx a m ω) i j c s
      else 0 := by
  have hnc := b7_nextCoord_run ctx a hact hc
  have hrec := recoverRich_proj_eq ctx a m ω hact
  unfold concreteRawPair
  rw [hnc]
  rw [concreteProc_run_eq_proj] at *
  dsimp only
  rw [hrec]
  by_cases hx : (richRun ctx a m ω).isExtra = false
  · have h1 : (projBranchState ctx (richRun ctx a m ω)).status = .active ∧
        (projBranchState ctx (richRun ctx a m ω)).isExtra = false ∧ i.1 ∈ heatNearSet ctx.D.inp ∧
        j.1 ∈ heatNearSet ctx.D.inp := ⟨hact, hx, hi, hj⟩
    rw [ite_eq_left h1]
    by_cases ho : HeatBranchState.omitNearRev ctx.D i.1 c s = false ∧ HeatBranchState.omitNearRev ctx.D j.1 c s = false
    · rw [ite_eq_left ho, ite_eq_left ⟨hx, ho.1, ho.2⟩]; rfl
    · rw [ite_eq_right ho, ite_eq_right (fun h => ho ⟨h.2.1, h.2.2⟩)]
  · have h1 : ¬ ((projBranchState ctx (richRun ctx a m ω)).status = .active ∧
        (projBranchState ctx (richRun ctx a m ω)).isExtra = false ∧ i.1 ∈ heatNearSet ctx.D.inp ∧
        j.1 ∈ heatNearSet ctx.D.inp) := fun h => hx h.2.1
    rw [ite_eq_right h1, ite_eq_right (fun h => hx h.1)]

/-- Weighted increment minus the martingale increment (compensator + omitted + extra parts). -/
def b7Y (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i j : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : ℂ :=
  (((1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar : ℝ) : ℂ) * activeGInc ctx a ω m i j - b7MartInc ctx a ω i j m

/-- Pointwise step envelope for `‖b7Y‖`. -/
def b7StepBound (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i j : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) : ℝ :=
  open Classical in
  let r := richRun ctx a m ω
  let K16 : ℝ := 16 * ctx.D.inp.A_bound ^ 2 * heCpt ctx.D.C_in
  let late : ℝ := if ctx.D.inp.t ^ aPar < ctx.D.inp.lam then 1 else 0
  let U_of : ℝ := match r.nextPivot with
    | none => 0
    | some c => ‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1)
        (r.G_full (extInQ ctx.D c) (extInQ ctx.D c))‖
  let L_of : {w // w ∈ ctx.D.inp.Q} → ℝ := fun u => match r.nextPivot with
    | none => 0 | some c => ‖r.liveRow ctx u (extInQ ctx.D c)‖
  let NP : {w // w ∈ ctx.D.inp.Q} → ℝ := fun u =>
    if r.status = HeatStopStatus.active ∧ r.isExtra = false ∧
      (match r.nextPivot with
        | none => False
        | some c => (torusL1Dist L u.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)) then 1 else 0
  let NR : {w // w ∈ ctx.D.inp.Q} → ℝ := fun u =>
    if r.status = HeatStopStatus.active ∧
      (match r.nextPivot with
        | none => False
        | some c => heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true ∧
            (torusL1Dist L u.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)) then 1 else 0
  (if r.status = HeatStopStatus.active ∧ r.isExtra = false then
      heC1 ctx.D.C_in * (4 * ctx.D.inp.A_bound) *
        (Real.sqrt ctx.D.inp.t * (U_of + ctx.D.inp.t) * L_of i +
         Real.sqrt ctx.D.inp.t * (U_of + ctx.D.inp.t) * L_of j)
    else 0) +
  late * (K16 * (ctx.D.inp.t / ctx.D.inp.lam)) * (NP i + NP j) +
  late * (K16 * ctx.D.inp.lam) * (NR i + NR j) +
  K16 * Real.sqrt ctx.D.inp.t * (if r.status = HeatStopStatus.active ∧ r.isExtra = true then 1 else 0) +
  K16 * ctx.D.inp.t ^ (chiPar * betaPar) *
    (if r.status = HeatStopStatus.active ∧ r.isExtra = true then
      (match r.nextPivot with
        | none => (0 : ℝ) | some c => if heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) then 1 else 0)
     else 0)

/-- Real helper: `w ‖L_i‖ ‖L_j‖ ≤ 2 (2 A √t) (‖L_i‖ + ‖L_j‖)`. -/
lemma b7_weight_live {A s0 wi wj w li lj : ℝ} (hli : 0 ≤ li) (hlj : 0 ≤ lj)
    (hwi : 0 ≤ wi) (hwj : 0 ≤ wj)
    (hw : w ≤ 2 * max wi wj) (hai : wi * li ≤ 2 * A * s0) (haj : wj * lj ≤ 2 * A * s0) :
    w * li * lj ≤ 2 * (2 * A * s0) * (li + lj) := by
  have hmax : max wi wj ≤ wi + wj := max_le (by linarith) (by linarith)
  have h1 : w * (li * lj) ≤ (2 * (wi + wj)) * (li * lj) :=
    mul_le_mul_of_nonneg_right (hw.trans (by linarith [hmax])) (mul_nonneg hli hlj)
  have h2 : (wi * li) * lj ≤ (2 * A * s0) * lj := mul_le_mul_of_nonneg_right hai hlj
  have h3 : (wj * lj) * li ≤ (2 * A * s0) * li := mul_le_mul_of_nonneg_right haj hli
  calc w * li * lj = w * (li * lj) := by ring
    _ ≤ (2 * (wi + wj)) * (li * lj) := h1
    _ = 2 * ((wi * li) * lj + (wj * lj) * li) := by ring
    _ ≤ 2 * ((2 * A * s0) * lj + (2 * A * s0) * li) := by linarith
    _ = _ := by ring

lemma b7_omit_iff (u : Torus3D L) (c : {w // w ∈ ctx.D.extCoords}) (s : Bool) :
    HeatBranchState.omitNearRev ctx.D u c s = true ↔
      (ctx.D.inp.t ^ aPar < ctx.D.inp.lam ∧ heatIsReversal (ctx.D.inp.b_ext c.1) s = true ∧
        (torusL1Dist L u c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)) := by
  unfold HeatBranchState.omitNearRev; exact decide_eq_true_iff

set_option linter.unusedSimpArgs false in
/-- Pointwise bound `‖b7Y m‖ ≤ b7StepBound m` at every step. -/
lemma b7_Y_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {i j : {w // w ∈ ctx.D.inp.Q}}
    (hi : i.1 ∈ heatNearSet ctx.D.inp) (hj : j.1 ∈ heatNearSet ctx.D.inp) (m : ℕ) :
    ‖b7Y ctx a ω i j m‖ ≤ b7StepBound ctx a ω i j m := by
  classical
  have ht0 := ctx.D.inp.ht_pos; have hA := ctx.D.inp.hA_ge1
  have hCpt : 0 ≤ heCpt ctx.D.C_in := by unfold heCpt; linarith [ctx.D.hCin_ge1]
  have hC1 : 0 ≤ heC1 ctx.D.C_in := by
    unfold heC1; exact mul_nonneg (by norm_num) (le_max_of_le_left (by linarith [ctx.D.hCin_ge1]))
  have hlam0 := ctx.D.hlam_pos
  have hlam1 : ctx.D.inp.lam ≤ 1 := (ctx.ht_ok.2.1.trans (min_le_left _ _)).trans (by norm_num)
  have hsq0 : 0 < Real.sqrt ctx.D.inp.t := Real.sqrt_pos.mpr ht0
  have hsqsq : Real.sqrt ctx.D.inp.t * Real.sqrt ctx.D.inp.t = ctx.D.inp.t := Real.mul_self_sqrt ht0.le
  set K16 : ℝ := 16 * ctx.D.inp.A_bound ^ 2 * heCpt ctx.D.C_in with hK16
  have hK16nn : 0 ≤ K16 := by positivity
  by_cases hact : (richRun ctx a m ω).status = .active
  swap
  · have hY : b7Y ctx a ω i j m = 0 := by
      unfold b7Y b7MartInc activeGInc
      rw [concreteProc_nextCoord_eq, ite_eq_right hact]; simp [hact]
    rw [hY, norm_zero]; unfold b7StepBound; simp [hact]
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a m ω).2.1 hact).2
  obtain ⟨hrevP, hcs_all, hcs_nr, hmean, hw5, hL6, -, -, -, -⟩ := he5_step_pointwise ctx a ω hact hc
  set r := richRun ctx a m ω with hr_def
  set st := projBranchState ctx r with hst
  set Li := r.liveRow ctx i (extInQ ctx.D c)
  set Lj := r.liveRow ctx j (extInQ ctx.D c)
  set w : ℝ := (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar with hw_def
  set wi : ℝ := (1 + (torusL1Dist L i.1 c.1 : ℝ)) ^ betaPar
  set wj : ℝ := (1 + (torusL1Dist L j.1 c.1 : ℝ)) ^ betaPar
  set Uc := heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1) (r.G_full (extInQ ctx.D c) (extInQ ctx.D c))
  have hw0 : 0 ≤ w := Real.rpow_nonneg (by positivity) _
  have hwi0 : 0 ≤ wi := Real.rpow_nonneg (by positivity) _
  have hwj0 : 0 ≤ wj := Real.rpow_nonneg (by positivity) _
  have hwmax : w ≤ 2 * max wi wj := he5_dist_max_weight L i.1 j.1 c.1
  have hai : wi * ‖Li‖ ≤ 2 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t := hw5 i hi
  have haj : wj * ‖Lj‖ ≤ 2 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t := hw5 j hj
  have hLi : ‖Li‖ ≤ 2 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t := hL6 i hi
  have hLj : ‖Lj‖ ≤ 2 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t := hL6 j hj
  have hWL : w * ‖Li‖ * ‖Lj‖ ≤ 2 * (2 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t) * (‖Li‖ + ‖Lj‖) :=
    b7_weight_live (norm_nonneg _) (norm_nonneg _) hwi0 hwj0 hwmax hai haj
  have hWL2 : w * ‖Li‖ * ‖Lj‖ ≤ 16 * ctx.D.inp.A_bound ^ 2 * ctx.D.inp.t := by
    refine hWL.trans ?_
    have h1 : ‖Li‖ + ‖Lj‖ ≤ 4 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t := by linarith
    calc 2 * (2 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t) * (‖Li‖ + ‖Lj‖)
        ≤ 2 * (2 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t) * (4 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 16 * ctx.D.inp.A_bound ^ 2 * (Real.sqrt ctx.D.inp.t * Real.sqrt ctx.D.inp.t) := by ring
      _ = _ := by rw [hsqsq]
  -- norm of the pair value
  have hnormV : ∀ s, ‖b7PairVal ctx r i j c s‖ = (‖st.stepCoeff c s‖ / Real.sqrt ctx.D.inp.t) * (w * ‖Li‖ * ‖Lj‖) := fun s => by
    unfold b7PairVal
    rw [norm_mul, norm_mul, norm_mul, norm_div, Complex.norm_of_nonneg hw0,
      Complex.norm_of_nonneg (Real.sqrt_nonneg _)]; ring
  have hVall : ∀ s, ‖b7PairVal ctx r i j c s‖ ≤ K16 * ctx.D.inp.lam := fun s => by
    rw [hnormV s]
    have h1 : ‖st.stepCoeff c s‖ / Real.sqrt ctx.D.inp.t ≤ heCpt ctx.D.C_in * ctx.D.inp.lam / Real.sqrt ctx.D.inp.t / Real.sqrt ctx.D.inp.t :=
      div_le_div_of_nonneg_right (hcs_all s) hsq0.le
    calc (‖st.stepCoeff c s‖ / Real.sqrt ctx.D.inp.t) * (w * ‖Li‖ * ‖Lj‖)
        ≤ (heCpt ctx.D.C_in * ctx.D.inp.lam / Real.sqrt ctx.D.inp.t / Real.sqrt ctx.D.inp.t) *
            (16 * ctx.D.inp.A_bound ^ 2 * ctx.D.inp.t) :=
          mul_le_mul h1 hWL2 (by positivity) (by positivity)
      _ = heCpt ctx.D.C_in * ctx.D.inp.lam / Real.sqrt ctx.D.inp.t / Real.sqrt ctx.D.inp.t *
            (16 * ctx.D.inp.A_bound ^ 2 * (Real.sqrt ctx.D.inp.t * Real.sqrt ctx.D.inp.t)) := by rw [hsqsq]
      _ = K16 * ctx.D.inp.lam := by
          rw [div_div, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hsq0.ne' hsq0.ne'), hK16]; ring
  have hVnr : ∀ s, heatIsReversal (ctx.D.inp.b_ext c.1) s = false →
      ‖b7PairVal ctx r i j c s‖ ≤ K16 * Real.sqrt ctx.D.inp.t := fun s hs => by
    rw [hnormV s]
    have h1 : ‖st.stepCoeff c s‖ / Real.sqrt ctx.D.inp.t ≤ heCpt ctx.D.C_in / Real.sqrt ctx.D.inp.t :=
      div_le_div_of_nonneg_right (hcs_nr s hs) hsq0.le
    calc (‖st.stepCoeff c s‖ / Real.sqrt ctx.D.inp.t) * (w * ‖Li‖ * ‖Lj‖)
        ≤ (heCpt ctx.D.C_in / Real.sqrt ctx.D.inp.t) * (16 * ctx.D.inp.A_bound ^ 2 * ctx.D.inp.t) :=
          mul_le_mul h1 hWL2 (by positivity) (by positivity)
      _ = heCpt ctx.D.C_in / Real.sqrt ctx.D.inp.t *
            (16 * ctx.D.inp.A_bound ^ 2 * (Real.sqrt ctx.D.inp.t * Real.sqrt ctx.D.inp.t)) := by rw [hsqsq]
      _ = K16 * Real.sqrt ctx.D.inp.t := by
          rw [div_mul_eq_mul_div, div_eq_iff hsq0.ne', hK16]; ring
  set raw : Bool → ℂ := fun s =>
    if r.isExtra = false ∧ HeatBranchState.omitNearRev ctx.D i.1 c s = false ∧
        HeatBranchState.omitNearRev ctx.D j.1 c s = false then b7PairVal ctx r i j c s else 0 with hraw
  have hAG : activeGInc ctx a ω m i j = (st.stepCoeff c (ω c) / (Real.sqrt ctx.D.inp.t : ℂ)) * Li * Lj := by
    unfold activeGInc; simp only [← hr_def]; rw [ite_eq_left hact, hc]
  have hYeq : b7Y ctx a ω i j m =
      b7PairVal ctx r i j c (ω c) - (raw (ω c) - ∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * raw s) := by
    unfold b7Y b7MartInc
    rw [b7_nextCoord_run ctx a hact hc]
    dsimp only
    simp only [b7_rawPair_run ctx a hact hc hi hj, ← hr_def, hraw]
    rw [hAG]; unfold b7PairVal; ring
  have hβ0 : (0 : ℝ) ≤ betaPar := by unfold betaPar; norm_num
  set τ : ℝ := ctx.D.inp.t ^ (chiPar * betaPar) with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos ht0 _
  have hτ1 : τ ≤ 1 := Real.rpow_le_one ht0.le ctx.ht1 (by unfold chiPar betaPar; norm_num)
  have hfar : ∀ u : {w // w ∈ ctx.D.inp.Q}, u.1 ∈ heatNearSet ctx.D.inp →
      ¬ ((torusL1Dist L u.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)) →
      ‖r.liveRow ctx u (extInQ ctx.D c)‖ ≤ 2 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t * τ := by
    intro u hu hnu
    have hd := lt_of_not_ge hnu
    have htc : 0 ≤ ctx.D.inp.t ^ (-chiPar) := Real.rpow_nonneg ht0.le _
    have h1 : ctx.D.inp.t ^ (-chiPar) ≤ 1 + (torusL1Dist L u.1 c.1 : ℝ) := by linarith
    have h2 : (ctx.D.inp.t ^ (-chiPar)) ^ betaPar ≤ (1 + (torusL1Dist L u.1 c.1 : ℝ)) ^ betaPar :=
      Real.rpow_le_rpow htc h1 hβ0
    have h3 : (ctx.D.inp.t ^ (-chiPar)) ^ betaPar = τ⁻¹ := by
      rw [← Real.rpow_mul ht0.le, show -chiPar * betaPar = -(chiPar * betaPar) by ring, Real.rpow_neg ht0.le]
    rw [h3] at h2
    have h4 := hw5 u hu
    have h5 : τ⁻¹ * ‖r.liveRow ctx u (extInQ ctx.D c)‖ ≤ 2 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t :=
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h4
    calc ‖r.liveRow ctx u (extInQ ctx.D c)‖ = τ * (τ⁻¹ * ‖r.liveRow ctx u (extInQ ctx.D c)‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hτ0.ne', one_mul]
      _ ≤ τ * (2 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t) := mul_le_mul_of_nonneg_left h5 hτ0.le
      _ = _ := by ring
  have hVfar : ¬ ((torusL1Dist L i.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)) →
      ¬ ((torusL1Dist L j.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)) →
      ‖b7PairVal ctx r i j c (ω c)‖ ≤ K16 * τ := fun hni hnj => by
    rw [hnormV]
    have hfi := hfar i hi hni; have hfj := hfar j hj hnj
    have hW3 : w * ‖Li‖ * ‖Lj‖ ≤ 16 * ctx.D.inp.A_bound ^ 2 * ctx.D.inp.t * τ := by
      refine hWL.trans ?_
      calc 2 * (2 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t) * (‖Li‖ + ‖Lj‖)
          ≤ 2 * (2 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t) * (4 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t * τ) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 16 * ctx.D.inp.A_bound ^ 2 * (Real.sqrt ctx.D.inp.t * Real.sqrt ctx.D.inp.t) * τ := by ring
        _ = _ := by rw [hsqsq]
    have h1 : ‖st.stepCoeff c (ω c)‖ / Real.sqrt ctx.D.inp.t ≤ heCpt ctx.D.C_in * ctx.D.inp.lam / Real.sqrt ctx.D.inp.t / Real.sqrt ctx.D.inp.t :=
      div_le_div_of_nonneg_right (hcs_all _) hsq0.le
    calc (‖st.stepCoeff c (ω c)‖ / Real.sqrt ctx.D.inp.t) * (w * ‖Li‖ * ‖Lj‖)
        ≤ (heCpt ctx.D.C_in * ctx.D.inp.lam / Real.sqrt ctx.D.inp.t / Real.sqrt ctx.D.inp.t) *
            (16 * ctx.D.inp.A_bound ^ 2 * ctx.D.inp.t * τ) :=
          mul_le_mul h1 hW3 (by positivity) (by positivity)
      _ = heCpt ctx.D.C_in * ctx.D.inp.lam / Real.sqrt ctx.D.inp.t / Real.sqrt ctx.D.inp.t *
            (16 * ctx.D.inp.A_bound ^ 2 * (Real.sqrt ctx.D.inp.t * Real.sqrt ctx.D.inp.t) * τ) := by rw [hsqsq]
      _ = K16 * τ * ctx.D.inp.lam := by
          rw [div_div, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hsq0.ne' hsq0.ne'), hK16]; ring
      _ ≤ K16 * τ := mul_le_of_le_one_right (by positivity) hlam1
  have hA1nn : 0 ≤ heC1 ctx.D.C_in * (4 * ctx.D.inp.A_bound) *
      (Real.sqrt ctx.D.inp.t * (‖Uc‖ + ctx.D.inp.t) * ‖Li‖ + Real.sqrt ctx.D.inp.t * (‖Uc‖ + ctx.D.inp.t) * ‖Lj‖) := by
    positivity
  have hKtl : 0 ≤ K16 * (ctx.D.inp.t / ctx.D.inp.lam) := by positivity
  have hKl : 0 ≤ K16 * ctx.D.inp.lam := by positivity
  have hKs : 0 ≤ K16 * Real.sqrt ctx.D.inp.t := by positivity
  have hKτ : 0 ≤ K16 * τ := by positivity
  rw [hYeq]
  unfold b7StepBound
  simp only [← hr_def, hc, hact, true_and]
  rw [← hτ]
  rcases Bool.eq_false_or_eq_true r.isExtra with hx | hx
  · have hraw0 : ∀ s, raw s = 0 := fun s => by
      simp only [hraw, hx, Bool.true_eq_false, false_and, ite_false]
    simp only [hraw0, mul_zero, Finset.sum_const_zero, sub_zero]
    have hlate : ctx.D.inp.t ^ aPar < ctx.D.inp.lam := by
      by_contra hnl
      have h := (((richRun_invariant ctx a m ω).hcnts hact).2.2 hnl).2
      rw [← hr_def, hx] at h; exact Bool.noConfusion h
    by_cases hrv : heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true
    · by_cases hni : (torusL1Dist L i.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)
      · have h0 := hVall (ω c)
        simp only [hlate, hrv, hni, hx, Bool.true_eq_false, false_and, and_self, ite_true, ite_false,
          one_mul, zero_mul, mul_one, mul_zero, zero_add, add_zero]
        split_ifs <;> linarith
      · by_cases hnj : (torusL1Dist L j.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)
        · have h0 := hVall (ω c)
          simp only [hlate, hrv, hnj, hx, Bool.true_eq_false, false_and, and_self, ite_true, ite_false,
            one_mul, zero_mul, mul_one, mul_zero, zero_add, add_zero]
          split_ifs <;> linarith
        · have h0 := hVfar hni hnj
          simp only [hlate, hrv, hni, hnj, hx, Bool.true_eq_false, false_and, and_self, and_false, ite_true, ite_false,
            one_mul, zero_mul, mul_one, mul_zero, zero_add, add_zero]
          linarith
    · have hrv' : heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = false := Bool.eq_false_iff.mpr hrv
      have h0 := hVnr (ω c) hrv'
      simp only [hlate, hrv, hrv', hx, Bool.true_eq_false, Bool.false_eq_true, false_and, and_false, ite_true, ite_false,
        one_mul, zero_mul, mul_one, mul_zero, zero_add, add_zero]
      linarith
  · have hPnn : ∀ s, 0 ≤ ctx.P_ext.margin c s := fun s => ctx.P_ext.margin_nonneg c s
    have hVr : ∀ s, ‖b7PairVal ctx r i j c s - raw s‖ ≤
        (if ctx.D.inp.t ^ aPar < ctx.D.inp.lam ∧ ((torusL1Dist L i.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar) ∨
          (torusL1Dist L j.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)) then
          (if heatIsReversal (ctx.D.inp.b_ext c.1) s = true then K16 * ctx.D.inp.lam else 0) else 0) := fun s => by
      by_cases ho : HeatBranchState.omitNearRev ctx.D i.1 c s = false ∧ HeatBranchState.omitNearRev ctx.D j.1 c s = false
      · have h1 : raw s = b7PairVal ctx r i j c s := by
          rw [hraw]; exact ite_eq_left ⟨hx, ho⟩
        rw [h1, sub_self, norm_zero]; split_ifs <;> linarith
      · have h1 : raw s = 0 := by rw [hraw]; exact ite_eq_right (fun h => ho h.2)
        have h2 : ctx.D.inp.t ^ aPar < ctx.D.inp.lam ∧ heatIsReversal (ctx.D.inp.b_ext c.1) s = true ∧
            ((torusL1Dist L i.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar) ∨
              (torusL1Dist L j.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)) := by
          rcases Bool.eq_false_or_eq_true (HeatBranchState.omitNearRev ctx.D i.1 c s) with h3 | h3
          · obtain ⟨h4, h5, h6⟩ := (b7_omit_iff ctx i.1 c s).mp h3; exact ⟨h4, h5, Or.inl h6⟩
          · rcases Bool.eq_false_or_eq_true (HeatBranchState.omitNearRev ctx.D j.1 c s) with h4 | h4
            · obtain ⟨h5, h6, h7⟩ := (b7_omit_iff ctx j.1 c s).mp h4; exact ⟨h5, h6, Or.inr h7⟩
            · exact absurd ⟨h3, h4⟩ ho
        rw [h1, sub_zero, ite_eq_left ⟨h2.1, h2.2.2⟩, ite_eq_left h2.2.1]; exact hVall s
    have hG3 : ∑ s : Bool, ctx.P_ext.margin c s * ‖b7PairVal ctx r i j c s - raw s‖ ≤
        (if ctx.D.inp.t ^ aPar < ctx.D.inp.lam ∧ ((torusL1Dist L i.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar) ∨
          (torusL1Dist L j.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)) then
          K16 * (ctx.D.inp.t / ctx.D.inp.lam) else 0) := by
      split_ifs with hcd
      · calc ∑ s : Bool, ctx.P_ext.margin c s * ‖b7PairVal ctx r i j c s - raw s‖
            ≤ ∑ s : Bool, ctx.P_ext.margin c s *
                (if heatIsReversal (ctx.D.inp.b_ext c.1) s = true then K16 * ctx.D.inp.lam else 0) :=
              Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
                ((hVr s).trans (by rw [ite_eq_left hcd])) (hPnn s)
          _ = K16 * ctx.D.inp.lam * ∑ s : Bool, ctx.P_ext.margin c s *
                (if heatIsReversal (ctx.D.inp.b_ext c.1) s then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_; split_ifs <;> ring
          _ ≤ K16 * ctx.D.inp.lam * (ctx.D.inp.t / ctx.D.inp.lam ^ 2) := mul_le_mul_of_nonneg_left hrevP hKl
          _ = K16 * (ctx.D.inp.t / ctx.D.inp.lam) := by
              field_simp
      · refine (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
          ((hVr s).trans (by rw [ite_eq_right hcd])) (hPnn s)).trans ?_
        simp
    have hSPV : ‖∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * b7PairVal ctx r i j c s‖ ≤
        heC1 ctx.D.C_in * (4 * ctx.D.inp.A_bound) *
          (Real.sqrt ctx.D.inp.t * (‖Uc‖ + ctx.D.inp.t) * ‖Li‖ + Real.sqrt ctx.D.inp.t * (‖Uc‖ + ctx.D.inp.t) * ‖Lj‖) := by
      have heq : ∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * b7PairVal ctx r i j c s =
          ((w : ℂ) * Li * Lj / (Real.sqrt ctx.D.inp.t : ℂ)) * ∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * st.stepCoeff c s := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_; unfold b7PairVal; ring
      have hn : ‖(w : ℂ) * Li * Lj / (Real.sqrt ctx.D.inp.t : ℂ)‖ = w * ‖Li‖ * ‖Lj‖ / Real.sqrt ctx.D.inp.t := by
        rw [norm_div, norm_mul, norm_mul, Complex.norm_of_nonneg hw0, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [heq, norm_mul, hn]
      calc w * ‖Li‖ * ‖Lj‖ / Real.sqrt ctx.D.inp.t * ‖∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * st.stepCoeff c s‖
          ≤ w * ‖Li‖ * ‖Lj‖ / Real.sqrt ctx.D.inp.t * (heC1 ctx.D.C_in * Real.sqrt ctx.D.inp.t * (‖Uc‖ + ctx.D.inp.t)) :=
            mul_le_mul_of_nonneg_left hmean (by positivity)
        _ = heC1 ctx.D.C_in * (‖Uc‖ + ctx.D.inp.t) * (w * ‖Li‖ * ‖Lj‖) := by
            rw [div_mul_eq_mul_div, div_eq_iff hsq0.ne']; ring
        _ ≤ heC1 ctx.D.C_in * (‖Uc‖ + ctx.D.inp.t) *
              (2 * (2 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t) * (‖Li‖ + ‖Lj‖)) :=
            mul_le_mul_of_nonneg_left hWL (by positivity)
        _ = _ := by ring
    have hsplit : ∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * raw s =
        ∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * b7PairVal ctx r i j c s -
          ∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * (b7PairVal ctx r i j c s - raw s) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
    have hnS : ‖∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * (b7PairVal ctx r i j c s - raw s)‖ ≤
        ∑ s : Bool, ctx.P_ext.margin c s * ‖b7PairVal ctx r i j c s - raw s‖ :=
      (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => by
        rw [norm_mul, Complex.norm_of_nonneg (hPnn s)]))
    have hYle : ‖b7PairVal ctx r i j c (ω c) - (raw (ω c) - ∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * raw s)‖ ≤
        ‖b7PairVal ctx r i j c (ω c) - raw (ω c)‖ +
          ‖∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * b7PairVal ctx r i j c s‖ +
          ∑ s : Bool, ctx.P_ext.margin c s * ‖b7PairVal ctx r i j c s - raw s‖ := by
      rw [hsplit]
      have e : b7PairVal ctx r i j c (ω c) - (raw (ω c) - (∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * b7PairVal ctx r i j c s -
          ∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * (b7PairVal ctx r i j c s - raw s))) =
          (b7PairVal ctx r i j c (ω c) - raw (ω c)) + ∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * b7PairVal ctx r i j c s -
            ∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * (b7PairVal ctx r i j c s - raw s) := by ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have := norm_add_le (b7PairVal ctx r i j c (ω c) - raw (ω c))
        (∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * b7PairVal ctx r i j c s)
      linarith
    have hG2 := hVr (ω c)
    by_cases hl : ctx.D.inp.t ^ aPar < ctx.D.inp.lam <;>
    by_cases hni : (torusL1Dist L i.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar) <;>
    by_cases hnj : (torusL1Dist L j.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar) <;>
    by_cases hrv : heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true <;>
    simp only [hl, hni, hnj, hrv, hx, Bool.true_eq_false, Bool.false_eq_true, false_and, and_false, true_and,
      and_true, or_true, true_or, or_false, false_or, and_self, ite_true, ite_false, ↓reduceIte,
      one_mul, zero_mul, mul_one, mul_zero, zero_add, add_zero] at hG2 hG3 ⊢ <;>
    linarith

end GapB7a

end

end Anderson3D.HeatExec
