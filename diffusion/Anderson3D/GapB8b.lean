import Anderson3D.GapB8

/-!
# Part B, section 8b: Stop P2 never fires off `concreteBranchFail`

Discharges the increment budget `hInc` of `richRun_P2_of_rowInc_budget`.
`richRun_P2_of_not_fail`: on every state of the concrete run up to time `N` that is neither dead nor
ended by the spatial stop, the frozen-row `ℓ⁴` cap holds strictly.  `.numFail` states store the
prospective frozen rows, so this covers both the mid-step check and the child-checkpoint check.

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

section GapB8b

variable {L : ℕ} [NeZero L] (ctx : HeatExecCtx L)

/-- Scalar coefficient kept by the row channels at reply `s`. -/
def b8bKeep (r : RichHeatState ctx) (i : {w // w ∈ ctx.D.inp.Q}) (c : {w // w ∈ ctx.D.extCoords})
    (s : Bool) : ℂ :=
  if r.isExtra = false ∧ HeatBranchState.omitNearRev ctx.D i.1 c s = false then
    (projBranchState ctx r).stepCoeff c s else 0

lemma b8bKeep_pos {r : RichHeatState ctx} {i : {w // w ∈ ctx.D.inp.Q}} {c : {w // w ∈ ctx.D.extCoords}}
    {s : Bool} (h : r.isExtra = false ∧ HeatBranchState.omitNearRev ctx.D i.1 c s = false) :
    b8bKeep ctx r i c s = (projBranchState ctx r).stepCoeff c s := ite_eq_left h

lemma b8bKeep_neg {r : RichHeatState ctx} {i : {w // w ∈ ctx.D.inp.Q}} {c : {w // w ∈ ctx.D.extCoords}}
    {s : Bool} (h : ¬ (r.isExtra = false ∧ HeatBranchState.omitNearRev ctx.D i.1 c s = false)) :
    b8bKeep ctx r i c s = 0 := ite_eq_right h

/-- Realized raw row increment at an active step, as a scalar times the masked current row. -/
lemma b8b_rawRow2_run (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} {m : ℕ} {c : {w // w ∈ ctx.D.extCoords}}
    (hact : (richRun ctx a m ω).status = .active) (hc : (richRun ctx a m ω).nextPivot = some c)
    {i : {w // w ∈ ctx.D.inp.Q}} (hi : i.1 ∈ heatNearSet ctx.D.inp) (s : Bool)
    (j : {w // w ∈ ctx.D.inp.Q}) :
    concreteRawRow2 ctx a i ((mkConcreteHeatProc ctx a).run m ω) s j =
      if j ∈ Finset.univ.erase (extInQ ctx.D c) then
        b8bKeep ctx (richRun ctx a m ω) i c s * (richRun ctx a m ω).liveRow ctx i (extInQ ctx.D c) *
          (richRun ctx a m ω).hCur ctx (extInQ ctx.D c) j
      else 0 := by
  have hnc := b7_nextCoord_run ctx a hact hc
  have hrec := recoverRich_proj_eq ctx a m ω hact
  unfold concreteRawRow2
  rw [hnc]
  rw [concreteProc_run_eq_proj] at *
  dsimp only
  rw [hrec]
  by_cases hx : (richRun ctx a m ω).isExtra = false
  · have h1 : (projBranchState ctx (richRun ctx a m ω)).status = .active ∧
        (projBranchState ctx (richRun ctx a m ω)).isExtra = false ∧ i.1 ∈ heatNearSet ctx.D.inp := ⟨hact, hx, hi⟩
    rw [ite_eq_left h1]
    by_cases ho : HeatBranchState.omitNearRev ctx.D i.1 c s = false
    · rw [ite_eq_left ho, b8bKeep_pos ctx ⟨hx, ho⟩]; rfl
    · rw [ite_eq_right ho, b8bKeep_neg ctx (fun h => ho h.2)]; simp
  · have h1 : ¬ ((projBranchState ctx (richRun ctx a m ω)).status = .active ∧
        (projBranchState ctx (richRun ctx a m ω)).isExtra = false ∧ i.1 ∈ heatNearSet ctx.D.inp) := fun h => hx h.2.1
    rw [ite_eq_right h1, b8bKeep_neg ctx (fun h => hx h.1)]; simp

/-- Row increment minus its centered channel increment. -/
def b8bZ (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) (i : {w // w ∈ ctx.D.inp.Q}) (m : ℕ) :
    {w // w ∈ ctx.D.inp.Q} → ℂ :=
  activeRowInc ctx a ω m i - (b7bRawAt ctx a ω i m - b7bMeanAt ctx a ω i m)

/-- Scalar coefficient of `b8bZ`. -/
def b8bKappa (r : RichHeatState ctx) (i : {w // w ∈ ctx.D.inp.Q}) (c : {w // w ∈ ctx.D.extCoords})
    (s0 : Bool) : ℂ :=
  (projBranchState ctx r).stepCoeff c s0 -
    (b8bKeep ctx r i c s0 - ∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * b8bKeep ctx r i c s)

lemma b8b_Z_eq (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} {m : ℕ} {c : {w // w ∈ ctx.D.extCoords}}
    (hact : (richRun ctx a m ω).status = .active) (hc : (richRun ctx a m ω).nextPivot = some c)
    {i : {w // w ∈ ctx.D.inp.Q}} (hi : i.1 ∈ heatNearSet ctx.D.inp) :
    b8bZ ctx a ω i m = fun j => if j ∈ Finset.univ.erase (extInQ ctx.D c) then
      (b8bKappa ctx (richRun ctx a m ω) i c (ω c) * (richRun ctx a m ω).liveRow ctx i (extInQ ctx.D c)) *
        (richRun ctx a m ω).hCur ctx (extInQ ctx.D c) j else 0 := by
  funext j
  have hnc := b7_nextCoord_run ctx a hact hc
  have hR : b7bRawAt ctx a ω i m j = concreteRawRow2 ctx a i ((mkConcreteHeatProc ctx a).run m ω) (ω c) j := by
    unfold b7bRawAt; rw [hnc]
  have hE : b7bMeanAt ctx a ω i m j = ∑ s : Bool, (ctx.P_ext.margin c s : ℂ) *
      concreteRawRow2 ctx a i ((mkConcreteHeatProc ctx a).run m ω) s j := by
    unfold b7bMeanAt AdaptiveQueryProcess.stepMeanVec; rw [hnc]
  unfold b8bZ
  rw [Pi.sub_apply, Pi.sub_apply, hR, hE, b7b_activeRowInc_eq ctx a ω hact hc i]
  simp only [b8b_rawRow2_run ctx a hact hc hi]
  by_cases hj : j ∈ Finset.univ.erase (extInQ ctx.D c)
  · simp only [ite_eq_left hj]
    unfold b8bKappa
    rw [sub_mul, sub_mul, sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul]
    congr 2
    exact Finset.sum_congr rfl fun s _ => by ring
  · simp only [ite_eq_right hj]; simp

lemma b8b_Z_zero (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} {m : ℕ} (hact : ¬ (richRun ctx a m ω).status = .active)
    (i : {w // w ∈ ctx.D.inp.Q}) : b8bZ ctx a ω i m = 0 := by
  have hnc : (mkConcreteHeatProc ctx a).nextCoord ((mkConcreteHeatProc ctx a).run m ω) = none := by
    rw [concreteProc_nextCoord_eq, ite_eq_right hact]
  unfold b8bZ b7bRawAt b7bMeanAt AdaptiveQueryProcess.stepMeanVec
  rw [hnc, b7b_activeRowInc_zero ctx a ω (fun h => hact h.1) i]; simp

/-- Scalar estimate: coefficient times live row is inside the row envelope. -/
lemma b8b_kappa_live_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} {m : ℕ} {c : {w // w ∈ ctx.D.extCoords}}
    (hact : (richRun ctx a m ω).status = .active) (hc : (richRun ctx a m ω).nextPivot = some c)
    {i : {w // w ∈ ctx.D.inp.Q}} (hi : i.1 ∈ heatNearSet ctx.D.inp) :
    ‖b8bKappa ctx (richRun ctx a m ω) i c (ω c)‖ * ‖(richRun ctx a m ω).liveRow ctx i (extInQ ctx.D c)‖ ≤
      b8RowEnv ctx a ω i m := by
  classical
  have ht0 := ctx.D.inp.ht_pos; have hA := ctx.D.inp.hA_ge1
  have hCpt : 0 < heCpt ctx.D.C_in := (heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 hA).1
  have hC1 : 0 < heC1 ctx.D.C_in := (heConsts_pos ctx.D.hcD_pos ctx.D.hCin_ge1 hA).2.1
  have hlam0 := ctx.D.hlam_pos
  have hlam1 : ctx.D.inp.lam ≤ 1 := (ctx.ht_ok.2.1.trans (min_le_left _ _)).trans (by norm_num)
  have hsq0 : 0 < Real.sqrt ctx.D.inp.t := Real.sqrt_pos.mpr ht0
  obtain ⟨hrevP, hcs_all, hcs_nr, hmean, hw5, hL6, -, -, -, -⟩ := he5_step_pointwise ctx a ω hact hc
  have hU : b8U ctx a ω m = ‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1)
      ((richRun ctx a m ω).G_full (extInQ ctx.D c) (extInQ ctx.D c))‖ := by unfold b8U; rw [hc]
  have hLe : b8L ctx a ω i m = ‖(richRun ctx a m ω).liveRow ctx i (extInQ ctx.D c)‖ := by unfold b8L; rw [hc]
  have hNP0 : 0 ≤ b8NP ctx a ω i m := by unfold b8NP; split_ifs <;> norm_num
  have hNR0 : 0 ≤ b8NR ctx a ω i m := by unfold b8NR; split_ifs <;> norm_num
  have hEx0 : 0 ≤ b8Ex ctx a ω m := by unfold b8Ex; split_ifs <;> norm_num
  have hLt0 : 0 ≤ b8Late ctx := by unfold b8Late; split_ifs <;> norm_num
  have hER0 : 0 ≤ b8ExRev ctx a ω m := by
    unfold b8ExRev; rw [hc]; dsimp only
    split_ifs <;> norm_num
  have hUn : 0 ≤ b8U ctx a ω m := by rw [hU]; exact norm_nonneg _
  have hLn : 0 ≤ b8L ctx a ω i m := by rw [hLe]; exact norm_nonneg _
  have hP0 : 0 ≤ b8Prim ctx a ω i m := by unfold b8Prim; split_ifs <;> positivity
  have hNR1 : heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true →
      (torusL1Dist L i.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar) → b8NR ctx a ω i m = 1 := fun h1 h2 => by
    unfold b8NR; rw [hc]; exact ite_eq_left ⟨hact, h1, h2⟩
  have hli := hL6 i hi
  rw [← hLe] at hli ⊢
  set l0 := b8L ctx a ω i m with hl0
  set K2 : ℝ := 2 * ctx.D.inp.A_bound * heCpt ctx.D.C_in with hK2
  have hK20 : 0 ≤ K2 := by positivity
  -- crude jump times live row
  have hjump : (heCpt ctx.D.C_in * ctx.D.inp.lam / Real.sqrt ctx.D.inp.t) * l0 ≤ K2 * ctx.D.inp.lam := by
    refine (mul_le_mul_of_nonneg_left hli (by positivity)).trans (le_of_eq ?_)
    rw [hK2]; field_simp
  have hτ0 : 0 ≤ ctx.D.inp.t ^ (chiPar * betaPar) := Real.rpow_nonneg ht0.le _
  have hsum0 : 0 ≤ heC1 ctx.D.C_in * b8Prim ctx a ω i m := mul_nonneg hC1.le hP0
  have hs2 : 0 ≤ K2 * (b8Late ctx * (ctx.D.inp.t / ctx.D.inp.lam)) * b8NP ctx a ω i m := by positivity
  have hs3 : 0 ≤ K2 * (b8Late ctx * ctx.D.inp.lam) * b8NR ctx a ω i m := by positivity
  have hs4 : 0 ≤ K2 * Real.sqrt ctx.D.inp.t * b8Ex ctx a ω m := by positivity
  have hs5 : 0 ≤ K2 * ctx.D.inp.t ^ (chiPar * betaPar) * b8ExRev ctx a ω m := by positivity
  have hEnv : b8RowEnv ctx a ω i m =
      heC1 ctx.D.C_in * b8Prim ctx a ω i m +
      K2 * (b8Late ctx * (ctx.D.inp.t / ctx.D.inp.lam)) * b8NP ctx a ω i m +
      K2 * (b8Late ctx * ctx.D.inp.lam) * b8NR ctx a ω i m +
      K2 * Real.sqrt ctx.D.inp.t * b8Ex ctx a ω m +
      K2 * ctx.D.inp.t ^ (chiPar * betaPar) * b8ExRev ctx a ω m := rfl
  rcases Bool.eq_false_or_eq_true (richRun ctx a m ω).isExtra with hx | hx
  · -- extra step: no channel increment
    have hkeep : ∀ s, b8bKeep ctx (richRun ctx a m ω) i c s = 0 := fun s => by
      unfold b8bKeep; exact ite_eq_right fun h => by rw [hx] at h; exact Bool.noConfusion h.1
    have hκ : b8bKappa ctx (richRun ctx a m ω) i c (ω c) =
        (projBranchState ctx (richRun ctx a m ω)).stepCoeff c (ω c) := by
      unfold b8bKappa; simp only [hkeep, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [hκ]
    have hlate : ctx.D.inp.t ^ aPar < ctx.D.inp.lam := by
      by_contra hnl
      have h := (((richRun_invariant ctx a m ω).hcnts hact).2.2 hnl).2
      rw [hx] at h; exact Bool.noConfusion h
    have hEx1 : b8Ex ctx a ω m = 1 := by unfold b8Ex; exact ite_eq_left ⟨hact, hx⟩
    by_cases hrv : heatIsReversal (ctx.D.inp.b_ext c.1) (ω c) = true
    · by_cases hni : (torusL1Dist L i.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)
      · have h1 := (mul_le_mul_of_nonneg_right (hcs_all (ω c)) hLn).trans hjump
        have h2 : K2 * (b8Late ctx * ctx.D.inp.lam) * b8NR ctx a ω i m = K2 * ctx.D.inp.lam := by
          rw [hNR1 hrv hni, b8Late_eq_one ctx hlate]; ring
        rw [hEnv]; linarith
      · -- far extra reversal: use the spatial weight
        have hER1 : b8ExRev ctx a ω m = 1 := by
          unfold b8ExRev; rw [ite_eq_left ⟨hact, hx⟩, hc]; exact ite_eq_left hrv
        have hβ0 : (0 : ℝ) ≤ betaPar := by unfold betaPar; norm_num
        have hτ : 0 < ctx.D.inp.t ^ (chiPar * betaPar) := Real.rpow_pos_of_pos ht0 _
        have htc : 0 ≤ ctx.D.inp.t ^ (-chiPar) := Real.rpow_nonneg ht0.le _
        have h1 : ctx.D.inp.t ^ (-chiPar) ≤ 1 + (torusL1Dist L i.1 c.1 : ℝ) := by linarith [lt_of_not_ge hni]
        have h2 := Real.rpow_le_rpow htc h1 hβ0
        rw [← Real.rpow_mul ht0.le, show -chiPar * betaPar = -(chiPar * betaPar) by ring,
          Real.rpow_neg ht0.le] at h2
        have h4 := hw5 i hi
        rw [← hLe] at h4
        have h5 := (mul_le_mul_of_nonneg_right h2 hLn).trans h4
        have h6 : l0 ≤ 2 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t * ctx.D.inp.t ^ (chiPar * betaPar) := by
          rw [inv_mul_le_iff₀ hτ] at h5; linarith
        have h7 : (heCpt ctx.D.C_in * ctx.D.inp.lam / Real.sqrt ctx.D.inp.t) * l0 ≤
            K2 * ctx.D.inp.t ^ (chiPar * betaPar) * ctx.D.inp.lam := by
          refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans (le_of_eq ?_)
          rw [hK2]; field_simp
        have h8 : K2 * ctx.D.inp.t ^ (chiPar * betaPar) * ctx.D.inp.lam ≤ K2 * ctx.D.inp.t ^ (chiPar * betaPar) :=
          mul_le_of_le_one_right (by positivity) hlam1
        have h9 := mul_le_mul_of_nonneg_right (hcs_all (ω c)) hLn
        rw [hEnv, hER1]; linarith
    · have h1 := mul_le_mul (hcs_nr (ω c) (Bool.eq_false_iff.mpr hrv)) hli hLn hCpt.le
      rw [hEnv, hEx1]
      have h2 : heCpt ctx.D.C_in * (2 * ctx.D.inp.A_bound * Real.sqrt ctx.D.inp.t) = K2 * Real.sqrt ctx.D.inp.t := by
        rw [hK2]; ring
      linarith
  · -- primary step
    set cs : Bool → ℂ := fun s => (projBranchState ctx (richRun ctx a m ω)).stepCoeff c s with hcs
    set J : ℝ := heCpt ctx.D.C_in * ctx.D.inp.lam / Real.sqrt ctx.D.inp.t with hJ
    have hJ0 : 0 ≤ J := by positivity
    have hPnn : ∀ s, 0 ≤ ctx.P_ext.margin c s := fun s => ctx.P_ext.margin_nonneg c s
    have hdiff : ∀ s, ‖cs s - b8bKeep ctx (richRun ctx a m ω) i c s‖ ≤
        (if HeatBranchState.omitNearRev ctx.D i.1 c s = true then J else 0) := fun s => by
      by_cases ho : HeatBranchState.omitNearRev ctx.D i.1 c s = true
      · have h1 : b8bKeep ctx (richRun ctx a m ω) i c s = 0 := by
          unfold b8bKeep; exact ite_eq_right fun h => by rw [ho] at h; exact Bool.noConfusion h.2
        rw [h1, sub_zero, ite_eq_left ho]; exact hcs_all s
      · have h1 : b8bKeep ctx (richRun ctx a m ω) i c s = cs s := by
          unfold b8bKeep; exact ite_eq_left ⟨hx, Bool.eq_false_iff.mpr ho⟩
        rw [h1, sub_self, norm_zero, ite_eq_right ho]
    have hκ : b8bKappa ctx (richRun ctx a m ω) i c (ω c) =
        (cs (ω c) - b8bKeep ctx (richRun ctx a m ω) i c (ω c)) + ∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * cs s -
          ∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * (cs s - b8bKeep ctx (richRun ctx a m ω) i c s) := by
      unfold b8bKappa
      simp only [mul_sub, Finset.sum_sub_distrib]; ring
    have hPrim1 : b8Prim ctx a ω i m = Real.sqrt ctx.D.inp.t * (b8U ctx a ω m + ctx.D.inp.t) * l0 := by
      unfold b8Prim; exact ite_eq_left ⟨hact, hx⟩
    -- first-order mean
    have hM : ‖∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * cs s‖ * l0 ≤ heC1 ctx.D.C_in * b8Prim ctx a ω i m := by
      have h1 := hmean
      rw [← hU] at h1
      refine (mul_le_mul_of_nonneg_right h1 hLn).trans (le_of_eq ?_)
      rw [hPrim1]; ring
    -- realized omitted reversal
    have hO : ‖cs (ω c) - b8bKeep ctx (richRun ctx a m ω) i c (ω c)‖ * l0 ≤
        K2 * (b8Late ctx * ctx.D.inp.lam) * b8NR ctx a ω i m := by
      refine (mul_le_mul_of_nonneg_right (hdiff (ω c)) hLn).trans ?_
      split_ifs with ho
      · obtain ⟨h1, h2, h3⟩ := (b7_omit_iff ctx i.1 c (ω c)).mp ho
        rw [hNR1 h2 h3, b8Late_eq_one ctx h1, one_mul, mul_one]; exact hjump
      · rw [zero_mul]; exact hs3
    -- omitted mean
    have hQ : ‖∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * (cs s - b8bKeep ctx (richRun ctx a m ω) i c s)‖ * l0 ≤
        K2 * (b8Late ctx * (ctx.D.inp.t / ctx.D.inp.lam)) * b8NP ctx a ω i m := by
      have h1 : ‖∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * (cs s - b8bKeep ctx (richRun ctx a m ω) i c s)‖ ≤
          ∑ s : Bool, ctx.P_ext.margin c s * (if HeatBranchState.omitNearRev ctx.D i.1 c s = true then J else 0) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => by
          rw [norm_mul, Complex.norm_of_nonneg (hPnn s)]
          exact mul_le_mul_of_nonneg_left (hdiff s) (hPnn s))
      by_cases hcd : ctx.D.inp.t ^ aPar < ctx.D.inp.lam ∧ (torusL1Dist L i.1 c.1 : ℝ) ≤ 2 * ctx.D.inp.t ^ (-chiPar)
      · have h2 : ∑ s : Bool, ctx.P_ext.margin c s *
              (if HeatBranchState.omitNearRev ctx.D i.1 c s = true then J else 0) ≤
            J * (ctx.D.inp.t / ctx.D.inp.lam ^ 2) := by
          refine le_trans (Finset.sum_le_sum fun s _ => ?_)
            ((le_of_eq (Finset.mul_sum _ _ _).symm).trans (mul_le_mul_of_nonneg_left hrevP hJ0))
          by_cases ho : HeatBranchState.omitNearRev ctx.D i.1 c s = true
          · have h3 := ((b7_omit_iff ctx i.1 c s).mp ho).2.1
            rw [ite_eq_left ho, ite_eq_left h3]; linarith
          · rw [ite_eq_right ho, mul_zero]
            exact mul_nonneg hJ0 (mul_nonneg (hPnn s) (by split_ifs <;> norm_num))
        have hNP1 : b8NP ctx a ω i m = 1 := by
          unfold b8NP; rw [hc]; exact ite_eq_left ⟨hact, hx, hcd.2⟩
        rw [hNP1, b8Late_eq_one ctx hcd.1, one_mul, mul_one]
        calc _ ≤ J * (ctx.D.inp.t / ctx.D.inp.lam ^ 2) * l0 := mul_le_mul_of_nonneg_right (h1.trans h2) hLn
          _ = (J * l0) * (ctx.D.inp.t / ctx.D.inp.lam ^ 2) := by ring
          _ ≤ (K2 * ctx.D.inp.lam) * (ctx.D.inp.t / ctx.D.inp.lam ^ 2) :=
              mul_le_mul_of_nonneg_right hjump (by positivity)
          _ = K2 * (ctx.D.inp.t / ctx.D.inp.lam) := by field_simp
      · have h2 : ∑ s : Bool, ctx.P_ext.margin c s *
            (if HeatBranchState.omitNearRev ctx.D i.1 c s = true then J else 0) = 0 :=
          Finset.sum_eq_zero fun s _ => by
            rw [ite_eq_right (fun ho => hcd ⟨((b7_omit_iff ctx i.1 c s).mp ho).1,
              ((b7_omit_iff ctx i.1 c s).mp ho).2.2⟩), mul_zero]
        rw [h2] at h1
        have h3 := mul_le_mul_of_nonneg_right h1 hLn
        rw [zero_mul] at h3; exact h3.trans hs2
    have htri : ‖b8bKappa ctx (richRun ctx a m ω) i c (ω c)‖ ≤
        ‖cs (ω c) - b8bKeep ctx (richRun ctx a m ω) i c (ω c)‖ + ‖∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * cs s‖ +
          ‖∑ s : Bool, (ctx.P_ext.margin c s : ℂ) * (cs s - b8bKeep ctx (richRun ctx a m ω) i c s)‖ := by
      rw [hκ]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h := mul_le_mul_of_nonneg_right htri hLn
    rw [add_mul, add_mul] at h
    rw [hEnv]; linarith

/-- Per-step `ℓ⁴` envelope of the non-martingale part. -/
lemma b8b_Z_lpNorm4_le (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    (ω : {x // x ∈ ctx.D.extCoords} → Bool) {i : {w // w ∈ ctx.D.inp.Q}} (hi : i.1 ∈ heatNearSet ctx.D.inp) (m : ℕ) :
    lpNorm4 (b8bZ ctx a ω i m) ≤ 2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4) * b8RowEnv ctx a ω i m := by
  have ht0 := ctx.D.inp.ht_pos; have hA := ctx.D.inp.hA_ge1
  have hH : 0 ≤ ctx.H_val ^ ((1 : ℝ) / 4) := by unfold HeatExecCtx.H_val; positivity
  by_cases hact : (richRun ctx a m ω).status = .active
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((richRun_basic ctx a m ω).2.1 hact).2
    have hκ := b8b_kappa_live_le ctx a hact hc hi
    have hh := (he5_step_pointwise ctx a ω hact hc).2.2.2.2.2.2.2.1
    rw [b8b_Z_eq ctx a hact hc hi]
    refine (b7b_lpNorm4_masked_smul (Finset.univ.erase (extInQ ctx.D c))
      (b8bKappa ctx (richRun ctx a m ω) i c (ω c) * (richRun ctx a m ω).liveRow ctx i (extInQ ctx.D c))
      (fun j => (richRun ctx a m ω).hCur ctx (extInQ ctx.D c) j)).trans ?_
    rw [norm_mul, mul_comm (2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4))]
    exact mul_le_mul hκ hh (lpNorm4_nonneg _) (le_trans (by positivity) hκ)
  · have h0 : b8RowEnv ctx a ω i m = 0 := by
      unfold b8RowEnv b8Prim b8NP b8NR b8Ex b8ExRev
      simp only [hact, false_and, ite_false, mul_zero, add_zero]
    rw [b8b_Z_zero ctx a hact i, h0, mul_zero]
    simp [lpNorm4]

/-- **Row-increment budget** (the hypothesis `hInc` of `richRun_P2_of_rowInc_budget`). -/
theorem b7b_rowInc_budget (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a) {k : ℕ} (hk : k ≤ ctx.N)
    (hns : (richRun ctx a k ω).status ≠ .spatialFail)
    (i : {w // w ∈ ctx.D.inp.Q}) (hi : i.1 ∈ heatNearSet ctx.D.inp) :
    lpNorm4 (∑ m ∈ Finset.range k, activeRowInc ctx a ω m i) ≤
      (1 / 2 : ℝ) * (ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4)) := by
  have hA := ctx.D.inp.hA_ge1; have ht0 := ctx.D.inp.ht_pos
  have hH : 0 < ctx.H_val ^ ((1 : ℝ) / 4) := by unfold HeatExecCtx.H_val; positivity
  have heq : ∑ m ∈ Finset.range k, activeRowInc ctx a ω m i =
      ∑ m ∈ Finset.range k, (b7bRawAt ctx a ω i m - b7bMeanAt ctx a ω i m) +
        ∑ m ∈ Finset.range k, b8bZ ctx a ω i m := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by unfold b8bZ; abel
  have h1 := (b7b_mart_lpNorm4_lt ctx a hω i hk).le
  have ht1 : ctx.D.inp.t ^ (sPar / 2) ≤ 1 := Real.rpow_le_one ht0.le ctx.ht1 (by unfold sPar; norm_num)
  have h1' := mul_le_mul_of_nonneg_left ht1 hH.le
  have h2 : lpNorm4 (∑ m ∈ Finset.range k, b8bZ ctx a ω i m) ≤
      2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4) * (1 / 256) := by
    refine (he5_lpNorm4_sum_le _ _).trans ((Finset.sum_le_sum fun m _ => b8b_Z_lpNorm4_le ctx a ω hi m).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (b8_rowEnv_sum_le ctx a hω hk hns hi) (by positivity)
  have h3 : ctx.H_val ^ ((1 : ℝ) / 4) ≤ ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4) :=
    le_mul_of_one_le_left hH.le hA
  rw [heq]
  refine (he5_lpNorm4_add_le _ _).trans ?_
  linarith

/-- **Stop P2 never fires off the fail event.** -/
theorem richRun_P2_of_not_fail (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a) {k : ℕ} (hk : k ≤ ctx.N)
    (hnd : (richRun ctx a k ω).status ≠ .deadBranch) (hns : (richRun ctx a k ω).status ≠ .spatialFail) :
    ∀ i : {w // w ∈ ctx.D.inp.Q}, i.1 ∈ heatNearSet ctx.D.inp →
      lpNorm4 ((richRun ctx a k ω).frozenRow ctx i) < 15 / 16 * (2 * ctx.D.inp.A_bound * ctx.H_val ^ ((1 : ℝ) / 4)) :=
  fun i hi => richRun_P2_of_rowInc_budget ctx a ω k hnd i hi (b7b_rowInc_budget ctx a hω hk hns i hi)

/-- `checkP2` returns `true` on every such state. -/
theorem richRun_checkP2_of_not_fail (a : HeatBranchAddr ctx.M_init ctx.M_child ctx.J_max)
    {ω : {x // x ∈ ctx.D.extCoords} → Bool} (hω : ω ∉ concreteBranchFail ctx a) {k : ℕ} (hk : k ≤ ctx.N)
    (hnd : (richRun ctx a k ω).status ≠ .deadBranch) (hns : (richRun ctx a k ω).status ≠ .spatialFail) :
    checkP2 ctx (richRun ctx a k ω) = true := by
  unfold checkP2
  exact decide_eq_true fun i hi => (richRun_P2_of_not_fail ctx a hω hk hnd hns i hi).le.trans
    (mul_le_mul_of_nonneg_right ctx.D.inp.κ.lo (by
      have := ctx.D.inp.hA_ge1; have := ctx.D.inp.ht_pos; unfold HeatExecCtx.H_val; positivity))

end GapB8b

end

end Anderson3D.HeatExec
