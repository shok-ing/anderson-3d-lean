import Anderson3D.GapARetrySched
import Anderson3D.GapALTrialAt

/-!
# Part A, retry trial: `TrialIn` at the rollback of tile `j`

* `trialIn_retry`: `TrialIn` for the all-auxiliary configuration of tile `j`, from the rollback. On the
  history it uses only the positions `i < j`; nothing is asked at `j` or later, and the rejection of
  tile `j` is not needed.
* `trialIn_retry_of_sound`: the same with `GapTrans.SoundBefore` at `j` as the hypothesis on the history.
* `retryBound_of_sound`: `GapTrans.RetryBound` at `j` from `SoundBefore` at `j`, as the induction
  `GapTrans.soundBefore_all` asks.

`RetryRecords`, the form records along the path "sweep up to tile `j`, preconversion, slots of the
retry", are a hypothesis.
-/

namespace Anderson3D.OrdinaryTile.GapARetry

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.GapALegal hiding SiteOK
open Anderson3D.GapALegalForm Anderson3D.GapAL Anderson3D.GapAJoin Anderson3D.GapTrans
open Anderson3D.GapAUniform Anderson3D.OrdinaryTile.GapAPre Anderson3D.OrdinaryTile.GapAPass
open Anderson3D.Multiscale AndersonTools

noncomputable section

section Concrete

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L} {F : SeedFam P_priv I pSite} {A_pass : ℝ}
  {signOf : GlobalStageState H.L → Torus3D H.L → Bool} {s : Fin H.m}
  {ω : FullOmega H.L H.m PrivCoord PrivVal} {d : ∀ k, TileDecision (sched F A_pass signOf s) k}
  {st0 : GlobalStageState H.L} {τ τ' hz ηs : Torus3D H.L → Bool} {CD R₀ Rv η : ℝ}
  {hC : 0 ≤ schedC I.B} {hCD : 0 ≤ CD} {hA0 : 0 ≤ A_pass} {hCsp : 0 ≤ P.C_sp} {j : ℕ}

variable (F A_pass signOf s ω d st0 j) in
/-- **Form records of the retry of tile `j`**, at good prefixes, with total relative error `ε_L`. -/
def RetryRecords (hj : j < (sched F A_pass signOf s).order.length) (ε_L : ℝ) : Prop :=
  TrialRecords F A_pass signOf s ω d st0 j
    ((sched F A_pass signOf s).retryCfg (sched F A_pass signOf s).order[j])
    (signOf (rollbackM (sched F A_pass signOf s) (prefixAccM (sched F A_pass signOf s) ω d st0 j)
      (sched F A_pass signOf s).order[j]))
    (rollbackM (sched F A_pass signOf s) (prefixAccM (sched F A_pass signOf s) ω d st0 j)
      (sched F A_pass signOf s).order[j]) ε_L

/-- **The slots of the retry enter untouched**: the rollback changes only the pending marks. -/
theorem slotsFresh_retry (h : BeforeIn F A_pass signOf s ω d st0 τ τ' hz j)
    (hj : j < (sched F A_pass signOf s).order.length) {c : SiteConst}
    (hD : ∀ v ∈ st0.activeSet,
      SiteData₀ c (Replay.lambdaSq P.σ P.q H.m) (H.clock s.val) (st0.site v)) :
    SlotsFresh c ((sched F A_pass signOf s).retryCfg (sched F A_pass signOf s).order[j])
      (rollbackM (sched F A_pass signOf s) (prefixAccM (sched F A_pass signOf s) ω d st0 j)
        (sched F A_pass signOf s).order[j])
      (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass := fun v hv hnt => by
  obtain ⟨g1, g2⟩ := markPending_core (prefixAccM (sched F A_pass signOf s) ω d st0 j).st
    (hardAddM (sched F A_pass signOf s) (prefixAccM (sched F A_pass signOf s) ω d st0 j)
      (sched F A_pass signOf s).order[j]) v
  have h1 := slotsFresh_main h hj hD v hv (by rw [← g1.1]; exact hnt)
  exact ⟨h1.1, h1.2.congr g1 g2⟩

/-- **`TrialIn` at the retry of tile `j`.** -/
theorem trialIn_retry (hS : StageIn I CD A_pass R₀ Rv η hC hCD hA0 hCsp s ηs st0)
    (h : BeforeIn F A_pass signOf s ω d st0 τ τ' hz j)
    (hj : j < (sched F A_pass signOf s).order.length)
    {c : SiteConst} {e : ℝ} (hc : SiteFit P H s.val c e) {C_pre : ℝ} (hCp : CpreIn P C_pre) {ε_L : ℝ}
    (hε0 : 0 ≤ ε_L) (hε1 : ε_L ≤ 1 / 2) (hεt : ε_L ≤ H.clock s.val ^ Freedman.kPar)
    (het : e ≤ H.clock s.val ^ Freedman.kPar)
    (hR : RetryRecords F A_pass signOf s ω d st0 j hj ε_L) :
    TrialInRetry (sched F A_pass signOf s) ω d st0 j hj A_pass C_pre :=
  trialIn_of_tileEntry hS h hj (tileEntry_retry hS h hj) hc
    (slotsFresh_retry h hj (siteData_stage hS.legal hS.stage hc)) (same_markPending _ _ _ _) hCp
    (formSmall_of_fit _ hc hε0 hε1 hεt het) hR

/-- `BeforeIn` from `SoundBefore`, the truth of the reads and the metric data of the stage. -/
theorem beforeIn_of_sound (hT : SweepTruth (sched F A_pass signOf s) ω st0 τ τ' hz)
    (hM : ∃ (d' : ∀ k, TileDecision (sched F A_pass signOf s) k) (B N : ℕ),
      MetricSweep (sched F A_pass signOf s) ω d' st0 B N)
    (hB : SoundBefore (sched F A_pass signOf s) ω d st0 j) :
    BeforeIn F A_pass signOf s ω d st0 τ τ' hz j :=
  ⟨hT, fun i hi hij => (hB i hi hij).1, fun i hi hij => (hB i hi hij).2, hM⟩

/-- **`TrialIn` at the retry of tile `j`**, with `SoundBefore` at `j` as the hypothesis on the history. -/
theorem trialIn_retry_of_sound (hS : StageIn I CD A_pass R₀ Rv η hC hCD hA0 hCsp s ηs st0)
    (hT : SweepTruth (sched F A_pass signOf s) ω st0 τ τ' hz)
    (hM : ∃ (d' : ∀ k, TileDecision (sched F A_pass signOf s) k) (B N : ℕ),
      MetricSweep (sched F A_pass signOf s) ω d' st0 B N)
    (hB : SoundBefore (sched F A_pass signOf s) ω d st0 j)
    (hj : j < (sched F A_pass signOf s).order.length)
    {c : SiteConst} {e : ℝ} (hc : SiteFit P H s.val c e) {C_pre : ℝ} (hCp : CpreIn P C_pre) {ε_L : ℝ}
    (hε0 : 0 ≤ ε_L) (hε1 : ε_L ≤ 1 / 2) (hεt : ε_L ≤ H.clock s.val ^ Freedman.kPar)
    (het : e ≤ H.clock s.val ^ Freedman.kPar)
    (hR : RetryRecords F A_pass signOf s ω d st0 j hj ε_L) :
    TrialInRetry (sched F A_pass signOf s) ω d st0 j hj A_pass C_pre :=
  trialIn_retry hS (beforeIn_of_sound hT hM hB) hj hc hCp hε0 hε1 hεt het hR

end Concrete

/-- **The retry bound at `j` from soundness before `j`**: the step of the induction over the tiles. The
thresholds are chosen before the parameters `σ`, the horizon, the stage and the state. -/
theorem retryBound_of_sound (P₀ : ScaleParams) (B : ℕ) (hB : 100 ≤ B) (C_pre A_pass : ℝ)
    (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass)
    (hGron : scalarCwS C_pre P₀.c_r P₀.C_r P₀.c_A P₀.C_A * (22 + Real.log (schedC B)) * P₀.w <
      P₀.d_col / 4) :
    ∃ t_star lam_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧ 0 < lam_star ∧
      ∀ (P : ScaleParams), fld P = fld P₀ → CpreIn P C_pre → ∀ {H : HorizonConfig P}
        {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
        {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
        {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H}
        {pSite : PrivCoord → Torus3D H.L} {F : SeedFam P_priv I pSite}
        {signOf : GlobalStageState H.L → Torus3D H.L → Bool} (s : Fin H.m)
        (ω : FullOmega H.L H.m PrivCoord PrivVal) (d : ∀ k, TileDecision (sched F A_pass signOf s) k)
        (st0 : GlobalStageState H.L) {τ τ' hz ηs : Torus3D H.L → Bool} {CD R₀ Rv η : ℝ}
        {hC : 0 ≤ schedC I.B} {hCD : 0 ≤ CD} {hA0 : 0 ≤ A_pass} {hCsp : 0 ≤ P.C_sp}
        {c : SiteConst} {e ε_L : ℝ},
        I.B = B → H.clock 0 ≤ t_star → H.lam ≤ lam_star →
        StageIn I CD A_pass R₀ Rv η hC hCD hA0 hCsp s ηs st0 →
        SweepTruth (sched F A_pass signOf s) ω st0 τ τ' hz →
        (∃ (d' : ∀ k, TileDecision (sched F A_pass signOf s) k) (B N : ℕ),
          MetricSweep (sched F A_pass signOf s) ω d' st0 B N) →
        SiteFit P H s.val c e → 0 ≤ ε_L → ε_L ≤ 1 / 2 → ε_L ≤ H.clock s.val ^ Freedman.kPar →
        e ≤ H.clock s.val ^ Freedman.kPar →
        ∀ (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length),
          SoundBefore (sched F A_pass signOf s) ω d st0 j →
          RetryRecords F A_pass signOf s ω d st0 j hj ε_L →
          RetryBound (sched F A_pass signOf s) ω d st0 j hj := by
  obtain ⟨t_star, lam_star, ht0, ht1, hl, hmain⟩ :=
    retryBound_at P₀ B hB C_pre A_pass hC_pre hA_pass hGron
  refine ⟨t_star, lam_star, ht0, ht1, hl, ?_⟩
  intro P hP hCp H _ _ _ _ _ _ P_priv I pSite F signOf s ω d st0 τ τ' hz ηs CD R₀ Rv η hC hCD hA0 hCsp
    c e ε_L hIB hcl hlam hS hT hM hc h0 h1 h2 h3 j hj hSd hR
  exact hmain P hP s ω d st0 j hj hIB hcl hlam
    (trialIn_retry_of_sound hS hT hM hSd hj hc hCp h0 h1 h2 h3 hR)

end

end Anderson3D.OrdinaryTile.GapARetry
