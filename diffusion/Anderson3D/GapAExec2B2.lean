import Anderson3D.GapAExec2Run

/-!
# Part A: the run-level sweep execution `SweepExecutionB2`

* `SweepDagData`: the replay cuts and the numerical failure events (supplied by the replay side).
* `execB2`: the two-level sweep execution of `ExecDataM` for the concrete predicates `bufC (ExtraQ …)`,
  `bufMidC (ExtraQm …)`, from the stage theorem `Buf s → BufMid (s + 1)` (`StageMap`, the conclusion
  of `execM_bufMid`), constancy on cells and `SweepDagData`.
* `budget_ok`: the displacement budget `budget3` covers the reset and the auxiliary drift.
* `sigmaSmall_of_sigma`: `SigmaSmall` from bounds on `σ`.
-/

namespace Anderson3D.GapA.Exec

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset
open Anderson3D.GapALegal Anderson3D.Buf0 Anderson3D.Multiscale Anderson3D.GapAReset2
open Anderson3D.GapCLegal Anderson3D.FullAssemblyRepaired3 Anderson3D.Stage0Discharge
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular FamAuxPending)
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. Numerics -/

/-- **`SigmaSmall` from bounds on `σ`.** -/
theorem sigmaSmall_of_sigma (H : HorizonConfig P) {π : Par} (hCr : 0 ≤ P.C_r)
    (h1 : 3 * ((P.C_r + 1) * (2 * P.σ)) ≤ 1 / 1000) (h2 : 2 * P.σ ≤ P.w) (h3 : P.c_ell ≤ 1 / 2)
    (h4 : 3 / 2 ≤ P.C_ell) (h5 : CoreSmall P π (sweepKc P)) : SigmaSmall P H π where
  sweep := sweepSmall_of_sigma H hCr (by linarith) h2 h3 h4
  A1 := le_trans (by
    have := mul_le_mul_of_nonneg_left H.lam_le_two_sigma (by linarith : 0 ≤ P.C_r + 1)
    linarith) h1
  core := h5

/-- **The budget covers the first reset and the auxiliary drift.** -/
theorem budget_ok (H : HorizonConfig P) {I : Incl P} {π : Par} {α Cθ C_b : ℝ} (hα : α ≤ rootExp)
    (hα2 : α ≤ 1 / 2) (hCb0 : 0 ≤ C_b) (hCb : C_b ≤ Cθ) (hCe : 2 * P.C_ell ≤ Cθ * Real.sqrt P.q)
    (hCe0 : 0 ≤ P.C_ell) {s : ℕ} (hR : AllRooms P H I π s (budget3 H α Cθ s)) :
    C_b * rootEps (H.clock (s + 1)) ≤ budget3 H α Cθ s ∧ budget3 H α Cθ s ≤ 1 ∧
      P.C_ell * Real.sqrt (P.w * H.clock s) ≤ budget3 H α Cθ s := by
  have ht := H.clock_pos (s + 1)
  have ht1 := H.clock_le_one (s + 1)
  have hts := H.clock_pos s
  have hlog : 1 / 2 ≤ Real.log (2 / H.clock (s + 1)) := by
    have h1 : Real.log 2 ≤ Real.log (2 / H.clock (s + 1)) := by
      refine Real.log_le_log (by norm_num) ?_
      rw [le_div_iff₀ ht]; linarith
    linarith [Real.log_two_gt_d9]
  have hpα := Real.rpow_pos_of_pos ht α
  have hCθ : 0 ≤ Cθ := hCb0.trans hCb
  refine ⟨?_, ?_, ?_⟩
  · unfold rootEps budget3
    have h1 : H.clock (s + 1) ^ rootExp ≤ H.clock (s + 1) ^ α :=
      Real.rpow_le_rpow_of_exponent_ge ht ht1 hα
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ Real.log (2 / H.clock (s + 1)))
    exact mul_le_mul hCb h2 (mul_nonneg (Real.rpow_nonneg ht.le _) (by linarith)) hCθ
  · have h1 := hR.splice.A1
    have h2 := (BfSplice P H I π s).hA1 (s + 1)
    have h3 : (1 / 1000 : ℝ) ≤ (BfSplice P H I π s).A1 s :=
      Buf0.le_lin_up (by norm_num) ((π.splice s).pos s).le
    linarith
  · have h1 : Real.sqrt (P.w * H.clock s) ≤ Real.sqrt (H.clock s) :=
      Real.sqrt_le_sqrt (by nlinarith [P.hw_lt_quarter])
    have h2 : Real.sqrt P.q * Real.sqrt (H.clock s) = Real.sqrt (H.clock (s + 1)) := by
      rw [H.clock_succ, Real.sqrt_mul P.hq0.le]
    have h3 : Real.sqrt (H.clock (s + 1)) ≤ H.clock (s + 1) ^ α := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge ht ht1 hα2
    have h4 := mul_le_mul_of_nonneg_left h1 hCe0
    have h5 := mul_le_mul_of_nonneg_right hCe (Real.sqrt_nonneg (H.clock s))
    have h6 : Cθ * Real.sqrt P.q * Real.sqrt (H.clock s) ≤ Cθ * H.clock (s + 1) ^ α := by
      rw [mul_assoc, h2]; exact mul_le_mul_of_nonneg_left h3 hCθ
    have h7 : Cθ * H.clock (s + 1) ^ α * (1 / 2) ≤
        Cθ * H.clock (s + 1) ^ α * Real.log (2 / H.clock (s + 1)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    unfold budget3
    rw [← mul_assoc]; linarith

/-! ## 2. The builder -/

section Build

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]

variable (P H) in
/-- **Replay cuts and numerical failure events** of the sweep, as in `SweepExecutionB2`. -/
structure SweepDagData (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    (privSite : PrivCoord → Torus3D H.L) (K : SweepConsts) where
  dagCuts : FullOmega H.L H.m PrivCoord PrivVal → ReplayNode H.L P.Nc H.m → Finset ℝ
  dagBound : ReplayNode H.L P.Nc H.m → ℕ
  hdagBound_pos : ∀ v, 1 ≤ dagBound v
  hdagBound_ord : ∀ v : ReplayNode H.L P.Nc H.m, v.isClearingLayer = false →
    Real.log (dagBound v : ℝ) ≤ K.C_ord_cut * (1 + H.zClock v.stageIdx)
  hdagBound_heat : ∀ v : ReplayNode H.L P.Nc H.m, v.isClearingLayer = true →
    Real.log (dagBound v : ℝ) ≤ K.C_heat_cut * (1 + H.zClock v.stageIdx) ^ 2
  hdag_step : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (v : ReplayNode H.L P.Nc H.m),
    Replay.cellCount (dagCuts ω v) ≤
      dagBound v * Replay.cellCount
        (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds v).biUnion (dagCuts ω))
  ordNumFail : Fin H.m → Torus3D H.L → Finset (FullOmega H.L H.m PrivCoord PrivVal)
  ordNumFail_supp : ∀ (s : Fin H.m) (y : Torus3D H.L),
    ResetGeom.dependsOnlyOn
      (fullSpatialSupport (m := H.m) privSite
        (Finset.univ.filter fun u : Torus3D H.L =>
          (ResetGeom.torusL1Dist H.L y u : ℝ) ≤ (H.clock (s.val + 1)) ^ (-11 : ℝ)))
      (ordNumFail s y)
  ordNumFail_cyl : ∀ (s : Fin H.m) (y : Torus3D H.L),
    ∃ (α : Type) (_ : Fintype α) (A : Finset α)
      (C Fail : α → Finset (FullOmega H.L H.m PrivCoord PrivVal)),
      (∀ ω, (A.filter fun a => ω ∈ C a).card =
        Replay.cellCount (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds
          (.prelimReset s y)).biUnion (dagCuts ω))) ∧
      (∀ a ∈ A, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (Fail a) ≤
        Real.exp (-K.c_fail * (H.clock (s.val + 1)) ^ (-K.γ_fail)) *
          (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (C a)) ∧
      ordNumFail s y ⊆ A.biUnion Fail

variable {I : Incl P} {π : Par} {C_ord c_o C₁ : ℝ} {Qx Qmx : FamPred H PrivCoord PrivVal}

variable (I π C_ord c_o C₁ Qx Qmx) in
/-- **One stage of the execution maps `Buf s` to `BufMid (s + 1)`**: the conclusion of `execM_bufMid`,
for every entering family. -/
def StageMap (D : ExecDataM P H PrivCoord PrivVal) : Prop :=
  ∀ ω (s : Fin H.m) st_in prevCuts, bufC I π C_ord c_o (ExtraQ π Qx) s ω st_in prevCuts →
    bufMidC I π C_ord c_o (ExtraQm π C₁ Qmx) (s + 1) ω (execNextM D ω s st_in)
      (execCutsM D ω s st_in prevCuts)

/-- **The two-level sweep execution of the mass-aware run.** -/
def execB2 {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
    {privSite : PrivCoord → Torus3D H.L} {K : SweepConsts}
    (D : ExecDataM P H PrivCoord PrivVal) (hO : ∀ ω s, SchedOK D ω s)
    (hD : ∀ ω (s : Fin H.m) st_in prevCuts, bufC I π C_ord c_o (ExtraQ π Qx) s ω st_in prevCuts →
      DataConst D ω s st_in prevCuts)
    (hmap : StageMap I π C_ord c_o C₁ Qx Qmx D) (hC₁ : 0 < C₁)
    (hcl : H.clock 0 ≤ sharpClock P.q C₁)
    (hx : ∀ s : Fin H.m, ¬ s.val + 1 ≤ H.J_clear → ∀ ω st cuts, Qmx (s.val + 1) ω st cuts →
      Qx (s.val + 1) ω st cuts)
    (cellBound : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → ℕ)
    (G : SweepDagData P H P_priv privSite K) :
    SweepExecutionB2 P H PrivCoord PrivVal P_priv privSite K
      (bufC I π C_ord c_o (ExtraQ π Qx)) (bufMidC I π C_ord c_o (ExtraQm π C₁ Qmx)) where
  sweepState := fun ω s st_in _ _ _ => execSweepStateM D ω s st_in
  z₁ := fun ω s st_in _ _ _ => execZM D ω s st_in
  rStored₁ := fun ω s st_in _ _ _ => execRStoredM D ω s st_in
  sweepCuts := fun ω s st_in prevCuts _ _ => execCutsM D ω s st_in prevCuts
  cellBound := fun ω s _ _ _ _ => cellBound ω s
  cuts_mono := fun ω s st_in prevCuts _ _ => execCutsM_mono D ω s st_in prevCuts
  evalE := fun ω s st_in prevCuts _ _ h => execM_evalE D ω s st_in prevCuts h
  legal_reset := fun ω s st_in prevCuts _ hb E hE hn => by
    have h := ((hmap ω s st_in prevCuts hb).1.1 E hE hn).1.buf
    exact ⟨h.stage_eq, h.legal⟩
  buf_mid := fun ω s st_in prevCuts _ hb => hmap ω s st_in prevCuts hb
  buf_noclear := fun ω s st_in prevCuts _ hb hn =>
    bufMid_toBuf_extra hC₁ hcl (hx s hn ω _ _) (hmap ω s st_in prevCuts hb)
  active_const := fun ω s st_in prevCuts _ hb =>
    execSweepStateM_active_const (hO ω s) (hD ω s st_in prevCuts hb) hb.1.2
  dagCuts := G.dagCuts
  dagBound := G.dagBound
  hdagBound_pos := G.hdagBound_pos
  hdagBound_ord := G.hdagBound_ord
  hdagBound_heat := G.hdagBound_heat
  hdag_step := G.hdag_step
  ordNumFail := G.ordNumFail
  ordNumFail_supp := G.ordNumFail_supp
  ordNumFail_cyl := G.ordNumFail_cyl

end Build

end

end Anderson3D.GapA.Exec
