import Anderson3D.GapCCorePrec
import Anderson3D.GapCCoreFacts
import Anderson3D.GapLocPrec

/-!
# Part C, commit core: `SecondNear` proved

* `exists_resetPrecision` : constants of the precision of the stored reset, from
  `GapLoc.storedReset_precision`.
* `secondNear_run` : `SecondNear` for a stored run whose second reset is `resetLoc` with the depth
  constant of `exists_resetPrecision`; the clock conditions are `coreEx`.
-/

namespace Anderson3D.GapCCore

open Set
open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.SweepReset
open Anderson3D.HeatExec Anderson3D.Multiscale Anderson3D.Multiscale.MasterRepair3
open Anderson3D.GapBIn Anderson3D.GapCGlue Anderson3D.GapCLegal Anderson3D.GapALegal
open Anderson3D.GapCRow Anderson3D.GapAReset2 Anderson3D.FullAssemblyRepaired3
open Anderson3D.GapLoc Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open AndersonTools

noncomputable section

/-- Precision of the stored reset with the constants of `P` and the damping constant `c'`. -/
abbrev ResetPrecisionC (P : ScaleParams) (c' κ Cr t₁ : ℝ) : Prop :=
  ResetPrecision c' P.c_A (diagC P) P.C_A P.M_aux P.C_r P.ρ_shift P.C_met κ Cr t₁

/-- Precision of the stored reset with the constants of `P`. -/
abbrev ResetPrecisionP (P : ScaleParams) (κ Cr t₁ : ℝ) : Prop :=
  ResetPrecision P.c_r P.c_A (diagC P) P.C_A P.M_aux P.C_r P.ρ_shift P.C_met κ Cr t₁

/-- **Constants of the stored reset** with the damping constant `c'`, fixed before the clock. -/
theorem exists_resetPrecisionC (P : ScaleParams) {c' : ℝ} (hc0 : 0 < c') :
    ∃ κ Cr t₁ : ℝ, 0 < κ ∧ 0 < Cr ∧ 0 < t₁ ∧ t₁ ≤ 1 / 5 ∧ ResetPrecisionC P c' κ Cr t₁ := by
  have hG : 0 ≤ diagC P := by
    have := P.hcr_pos; have := P.hcA_pos; have := P.hcr_pos.trans_le P.hcr_le
    unfold diagC; positivity
  obtain ⟨κ, Cr, t₁, hκ, hCr, ht₁, h5, h⟩ := storedReset_precision c' P.c_A (diagC P) P.C_A P.M_aux
    P.C_r P.ρ_shift P.C_met hc0 P.hcA_pos hG
    (P.hcA_pos.le.trans P.hcA_le) P.hMaux_pos.le (P.hcr_pos.le.trans P.hcr_le)
    (by linarith [P.hρ_lo]) P.hρ_lt1 P.hCmet_pos.le
  exact ⟨κ, Cr, t₁, hκ, hCr, ht₁, h5, fun kf L _ hL S st ht htt hℓ hTT hco hmet hsz hU henv hst y hy hs
    hE he => h kf L hL S st ht hℓ hTT htt hco hmet hsz hU henv hst y hy hs hE he⟩

/-- The precision depends on the numeric constants only, so it passes from the reference parameters to
every `σ`. -/
theorem ResetPrecisionC.congr {P₀ P : ScaleParams} (N : NumEq P₀ P) {c' κ Cr t₁ : ℝ}
    (h : ResetPrecisionC P₀ c' κ Cr t₁) : ResetPrecisionC P c' κ Cr t₁ := by
  unfold ResetPrecisionC diagC at h ⊢
  rwa [N.C_r, N.c_A, N.C_A, N.M_aux, N.ρ_shift, N.C_met]

/-- `exists_resetPrecisionC` at `c' = P.c_r`. -/
theorem exists_resetPrecision (P : ScaleParams) :
    ∃ κ Cr t₁ : ℝ, 0 < κ ∧ 0 < Cr ∧ 0 < t₁ ∧ t₁ ≤ 1 / 5 ∧ ResetPrecisionP P κ Cr t₁ :=
  exists_resetPrecisionC P P.hcr_pos

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}
  {I : Buf0.Incl P} {π : Buf0.Par}

/-- **The second near bound of the stored run**, with a damping constant `c' ≤ P.c_r` in the stored reset. -/
theorem secondNear_runC {P₀ : ScaleParams} {C C₁ K Cθ t₀ C_ord c_o κ Cr t₁ c' : ℝ}
    (hc0 : 0 < c') (hc' : c' ≤ P.c_r)
    (hCθ : 0 ≤ Cθ) (hK : CoreConsts P₀ (cOut P C) C₁ K Cθ t₀)
    (N : CoreNumA P₀ exp3 Cθ t₀ H I π C_ord c_o) (hC : 0 ≤ C) {RL : RunLoc sch}
    (hD : RunLocOK RL P.u P.v) {Qfm : FamPred H PrivCoord PrivVal} (B0 : ℕ)
    (hcl : ∀ s, RL.clear s = clearLoc P H PrivCoord PrivVal B0 C s)
    (hrs : ∀ s : Fin H.m, RL.reset2 s = resetLoc H.L H.κ Cr c' (H.clock (s.val + 1)))
    (hP : ResetPrecisionC P c' κ Cr t₁) (hEx : ∀ s, coreEx Cθ t₁ κ (H.clock s)) :
    SecondNear RL B0 C K (bufMidC I π C_ord c_o (ExtraQm π C₁ (recAndM RL Qfm))) :=
  secondNear_of_precision hc0 hc' exp3_le hCθ hK N hC hD B0 hcl hrs hP (hEx 0).1 fun s => (hEx (s + 1)).2

/-- **The second near bound of the stored run.** -/
theorem secondNear_run {P₀ : ScaleParams} {C C₁ K Cθ t₀ C_ord c_o κ Cr t₁ : ℝ}
    (hCθ : 0 ≤ Cθ) (hK : CoreConsts P₀ (cOut P C) C₁ K Cθ t₀)
    (N : CoreNumA P₀ exp3 Cθ t₀ H I π C_ord c_o) (hC : 0 ≤ C) {RL : RunLoc sch}
    (hD : RunLocOK RL P.u P.v) {Qfm : FamPred H PrivCoord PrivVal} (B0 : ℕ)
    (hcl : ∀ s, RL.clear s = clearLoc P H PrivCoord PrivVal B0 C s)
    (hrs : ∀ s : Fin H.m, RL.reset2 s = resetLoc H.L H.κ Cr P.c_r (H.clock (s.val + 1)))
    (hP : ResetPrecisionP P κ Cr t₁) (hEx : ∀ s, coreEx Cθ t₁ κ (H.clock s)) :
    SecondNear RL B0 C K (bufMidC I π C_ord c_o (ExtraQm π C₁ (recAndM RL Qfm))) :=
  secondNear_runC P.hcr_pos le_rfl hCθ hK N hC hD B0 hcl hrs hP hEx

end

end Anderson3D.GapCCore
