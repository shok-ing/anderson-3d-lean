import Anderson3D.GapAPreTrial
import Anderson3D.GapALTrialSched
import Anderson3D.GapTransInd

/-!
# Part A, prefix legality: `TrialIn` along the exact run

* `StageStart`: the data at the start of one stage, without any decision.
* `beforeIn_of_sound`: `BeforeIn` from `StageStart` and `GapTrans.SoundBefore` (positions `i < j`).
* **`trialIn_exact`**: `TrialIn` at the accumulator `runAcc` of the exact run.
* **`firstTrials_of_records`**: `GapAPass.FirstTrials`, with `EnergyRecords` as the input on the forms.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal hiding SiteOK
open Anderson3D.GapALegalForm Anderson3D.GapAJoin Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.Multiscale AndersonTools Anderson3D.GapAL Anderson3D.GapLoc
open Anderson3D.GapCGlue Anderson3D.GapA

noncomputable section

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P : ScaleParams} {H : HorizonConfig P}
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  {F : SeedFam P_priv I pSite} {A_pass : ℝ}
  {signOf : GlobalStageState H.L → Torus3D H.L → Bool} {s : Fin H.m}
  {ω : FullOmega H.L H.m PrivCoord PrivVal} {st0 : GlobalStageState H.L}

variable (F A_pass signOf s ω st0) in
/-- **Start of one stage**: constants, buffer, truth of the reads, metric data, conversion constants. -/
structure StageStart (CD R₀ Rv η : ℝ) (hC : 0 ≤ schedC I.B) (hCD : 0 ≤ CD) (hA0 : 0 ≤ A_pass)
    (hCsp : 0 ≤ P.C_sp) (ηs τ τ' hz : Torus3D H.L → Bool) (c : SiteConst) (e : ℝ) : Prop where
  stage : StageIn I CD A_pass R₀ Rv η hC hCD hA0 hCsp s ηs st0
  truth : SweepTruth (sched F A_pass signOf s) ω st0 τ τ' hz
  metric : ∃ (d' : ∀ k, TileDecision (sched F A_pass signOf s) k) (B N : ℕ),
    MetricSweep (sched F A_pass signOf s) ω d' st0 B N
  fit : SiteFit P H s.val c e

variable {d : ∀ k, TileDecision (sched F A_pass signOf s) k} {CD R₀ Rv η : ℝ}
  {hC : 0 ≤ schedC I.B} {hCD : 0 ≤ CD} {hA0 : 0 ≤ A_pass} {hCsp : 0 ≤ P.C_sp}
  {ηs τ τ' hz : Torus3D H.L → Bool} {c : SiteConst} {e : ℝ} {j : ℕ}

theorem beforeIn_of_sound
    (h : StageStart F A_pass signOf s ω st0 CD R₀ Rv η hC hCD hA0 hCsp ηs τ τ' hz c e)
    (hb : GapTrans.SoundBefore (sched F A_pass signOf s) ω d st0 j) :
    BeforeIn F A_pass signOf s ω d st0 τ τ' hz j :=
  ⟨h.truth, fun i hi hij => (hb i hi hij).1, fun i hi hij => (hb i hi hij).2, h.metric⟩

section Run

variable (D : RunLoc fun s : Fin H.m => sched F A_pass signOf s) (e1 e2 : ResetFun H)

/-- **`TrialIn` at the accumulator of the exact run** before tile `j`. Soundness is used at the
positions before `j` only. -/
theorem trialIn_exact (S0 : GlobalStageState H.L) (E : ℝ)
    (h : StageStart F A_pass signOf s ω (exState D P.u P.v e1 e2 S0 E ω s.val) CD R₀ Rv η hC hCD hA0
      hCsp ηs τ τ' hz c e) (hj : j < (sched F A_pass signOf s).order.length)
    (hb : GapTrans.SoundBefore (sched F A_pass signOf s) ω
      (sweepDec (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) E)
      (exState D P.u P.v e1 e2 S0 E ω s.val) j)
    {C_pre : ℝ} (hCp : CpreIn P C_pre) {ε_L : ℝ}
    (hsm : FormSmall ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) c.εc ε_L)
    (hR : TrialRecords F A_pass signOf s ω
      (sweepDec (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) E)
      (exState D P.u P.v e1 e2 S0 E ω s.val) j
      ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
      (signOf (runAcc F A_pass signOf D P.u P.v e1 e2 S0 E s j ω).st)
      (runAcc F A_pass signOf D P.u P.v e1 e2 S0 E s j ω).st ε_L) :
    GapAPass.TrialIn ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
      (runAcc F A_pass signOf D P.u P.v e1 e2 S0 E s j ω).st
      (runAcc F A_pass signOf D P.u P.v e1 e2 S0 E s j ω).mass
      (signOf (runAcc F A_pass signOf D P.u P.v e1 e2 S0 E s j ω).st) A_pass C_pre :=
  trialIn_main h.stage (beforeIn_of_sound h hb) hj h.fit hCp hsm hR

/-- **`FirstTrials` from the start data of the stages, soundness before each tile, and the form
records.** The hypothesis at `(ω, s, E, j)` involves the decisions at positions `i < j` only. -/
theorem firstTrials_of_records (S0 : ℝ → GlobalStageState H.L)
    (bad : FullOmega H.L H.m PrivCoord PrivVal → Finset ℝ) {C_pre : ℝ} (hCp : CpreIn P C_pre)
    (hin : ∀ ω (s : Fin H.m), ∀ E ∈ Set.Ioo P.u P.v, E ∉ bad ω →
      ∃ (CD R₀ Rv η : ℝ) (hC : 0 ≤ schedC I.B) (hCD : 0 ≤ CD) (hA0 : 0 ≤ A_pass)
        (hCsp : 0 ≤ P.C_sp) (ηs τ τ' hz : Torus3D H.L → Bool) (cs : SiteConst) (e ε_L : ℝ),
        StageStart F A_pass signOf s ω (exState D P.u P.v e1 e2 (S0 E) E ω s.val) CD R₀ Rv η hC
          hCD hA0 hCsp ηs τ τ' hz cs e ∧
        ∀ j (hj : j < (sched F A_pass signOf s).order.length),
          GapTrans.SoundBefore (sched F A_pass signOf s) ω
            (sweepDec (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) E)
            (exState D P.u P.v e1 e2 (S0 E) E ω s.val) j ∧
          FormSmall ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) cs.εc ε_L ∧
          TrialRecords F A_pass signOf s ω
            (sweepDec (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) E)
            (exState D P.u P.v e1 e2 (S0 E) E ω s.val) j
            ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
            (signOf (runAcc F A_pass signOf D P.u P.v e1 e2 (S0 E) E s j ω).st)
            (runAcc F A_pass signOf D P.u P.v e1 e2 (S0 E) E s j ω).st ε_L) :
    GapAPass.FirstTrials D e1 e2 S0 bad C_pre := by
  intro ω s E hE hbad j hj
  obtain ⟨CD, R₀, Rv, η, hC, hCD, hA0, hCsp, ηs, τ, τ', hz, cs, e, ε_L, hst, hall⟩ := hin ω s E hE hbad
  obtain ⟨hb, hsm, hR⟩ := hall j hj
  exact trialIn_exact D e1 e2 (S0 E) E hst hj hb hCp hsm hR

end Run

end

end Anderson3D.OrdinaryTile.GapAPre
