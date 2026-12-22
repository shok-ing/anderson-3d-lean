import Anderson3D.GapAPreJoint

/-!
# Part A, prefix legality: `FirstRecords` and `RetryRecordsRow` from the records at one stage

* `StageRecords`: energy records of the first trial and of the retry at every position of a stage, from
  `StageStart` and `SoundBefore`, for all parameters with the constants of `P₀` and clocks up to `t₀`.
* **`exists_recordRows_band`**: `StageRecords` gives `FirstRecords` and `RetryRecordsRow` at the band.
* **`exists_firstRetry_band`**: hence `FirstStep` and `TrialInRetry`. The order of choice is
  `C_pre`, `q`, `C_L`, the thresholds `ℓ` and `t₀`, then `σ`, the horizon and the run.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal hiding SiteOK
open Anderson3D.GapALegalForm Anderson3D.GapAJoin Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.Multiscale AndersonTools Anderson3D.GapAL Anderson3D.GapLoc
open Anderson3D.GapCGlue Anderson3D.GapA Anderson3D.Buf0 Anderson3D.GapCLegal Anderson3D.GapC.Geo
open Anderson3D.Stage0Discharge
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular)
open Anderson3D.FullAssemblyRepaired3
open Anderson3D.FullAssemblyRepaired (bandP)

noncomputable section

/-- **Energy records at one stage**, for all parameters with the constants of `P₀` and all clocks up to
`t₀`: at every position with sound tiles before it, for the first trial and for the retry. -/
def StageRecords (P₀ : ScaleParams) (B₀ : ℕ) (A_pass C_pre C_L t₀ : ℝ) : Prop :=
  ∀ (P : ScaleParams) (H : HorizonConfig P),
    P.c_r = P₀.c_r → P.C_r = P₀.C_r → P.c_A = P₀.c_A → P.C_A = P₀.C_A → P.C_met = P₀.C_met →
    P.C_sp = P₀.C_sp → P.d_col = P₀.d_col → P.Nc = P₀.Nc → P.w = P₀.w → P.C_broad = P₀.C_broad →
    ∀ (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
      (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
      (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (I : SchedInp P H)
      (pSite : PrivCoord → Torus3D H.L) (F : SeedFam P_priv I pSite)
      (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
      (ω : FullOmega H.L H.m PrivCoord PrivVal) (d : ∀ k, TileDecision (sched F A_pass signOf s) k)
      (st0 : GlobalStageState H.L) (R₀ Rv η : ℝ) (hC : 0 ≤ schedC I.B) (hCD : 0 ≤ rowCD P)
      (hA0 : 0 ≤ A_pass) (hCsp : 0 ≤ P.C_sp) (ηs τ τ' hz : Torus3D H.L → Bool) (c : SiteConst) (e : ℝ),
      I.B = B₀ → H.clock s.val ≤ t₀ →
      StageStart F A_pass signOf s ω st0 (rowCD P) R₀ Rv η hC hCD hA0 hCsp ηs τ τ' hz c e →
      ∀ (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length),
        GapTrans.SoundBefore (sched F A_pass signOf s) ω d st0 j →
        TrialRecordsStep F A_pass signOf s ω d st0 j
            ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
            (signOf (prefixAccM (sched F A_pass signOf s) ω d st0 j).st)
            (prefixAccM (sched F A_pass signOf s) ω d st0 j).st C_pre (C_L * formClk (H.clock s.val)) ∧
          TrialRecordsStep F A_pass signOf s ω d st0 j
            ((sched F A_pass signOf s).retryCfg (sched F A_pass signOf s).order[j])
            (signOf (rollbackM (sched F A_pass signOf s) (prefixAccM (sched F A_pass signOf s) ω d st0 j)
              (sched F A_pass signOf s).order[j]))
            (rollbackM (sched F A_pass signOf s) (prefixAccM (sched F A_pass signOf s) ω d st0 j)
              (sched F A_pass signOf s).order[j]) C_pre (C_L * formClk (H.clock s.val))

section Band

variable {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1)
  (Nc : ℕ) (hNc : 1 ≤ Nc)

/-- **Both record rows at the band** from the records at one stage. -/
theorem exists_recordRows_band {Cin : ℝ} (hCin : 0 ≤ Cin) (hsp : 2 * stage0Csp ≤ Cin) {C_pre C_L t₁ : ℝ}
    (hC_L : 0 < C_L) (ht₁ : 0 < t₁)
    (hR : StageRecords (bandRef ha hab hb q hq_lo hq_lt1 Nc hNc) Freedman.BPar (aPass3 Cin) C_pre C_L t₁) :
    ∃ ℓ t₀ : ℝ, 0 < ℓ ∧ 0 < t₀ ∧ ∀ (σ_exec σ : ℝ) (hσ0 : 0 < σ)
      (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b)),
      let P := bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt
      let π := profile3 q hq_lo hq_lt1 exp3_pos
      ∀ (H : HorizonConfig P) (Ic : Incl P) (B0 : ℕ) (Cθ C₁ ℓ' : ℝ) (Ex : ℝ → Prop),
        Facts3 H Ic π B0 Cθ C₁ ℓ' Ex → H.lam ≤ ℓ → (∀ s, H.clock s ≤ t₀) →
        ∀ (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
          (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
          (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (I : SchedInp P H)
          (pSite : PrivCoord → Torus3D H.L) (F : SeedFam P_priv I pSite)
          (RL : RunLoc fun s : Fin H.m => sched F (aPass3 Cin) stageSign s) (rad : Fin H.m → ℝ)
          (Qx : FamPred H PrivCoord PrivVal), I.B = Freedman.BPar →
          FirstRecords RL rad (bufC Ic π (swCord Freedman.BPar 4096) (swSep q) (ExtraQ π Qx)) C_pre C_L ∧
          RetryRecordsRow RL rad (bufC Ic π (swCord Freedman.BPar 4096) (swSep q) (ExtraQ π Qx))
            C_pre C_L := by
  obtain ⟨ℓ, t₀, hℓ, ht₀, h⟩ := exists_stageStart_band ha hab hb q hq_lo hq_lt1 Nc hNc hCin hsp hC_L
  refine ⟨ℓ, min t₀ t₁, hℓ, lt_min ht₀ ht₁, ?_⟩
  intro σ_exec σ hσ0 hσ_lt P π H Ic B0 Cθ C₁ ℓ' Ex hF hl hs PrivCoord _ _ PrivVal _ _ P_priv I pSite F
    RL rad Qx hIB
  constructor
  · intro ω s st_in prevCuts hin E hE hn sc d j hj hsb
    obtain ⟨hC, hCD, hA0, hCsp, c, hS, -⟩ := h σ_exec σ hσ0 hσ_lt H Ic B0 Cθ C₁ ℓ' Ex hF hl
      (fun s => (hs s).trans (min_le_left _ _)) PrivCoord PrivVal P_priv I pSite F Qx ω s st_in prevCuts
      hIB hin
    exact (hR P H rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl PrivCoord PrivVal P_priv I pSite F stageSign s
      ω d (st_in E) _ _ _ hC hCD hA0 hCsp _ _ _ _ c _ hIB ((hs s).trans (min_le_right _ _))
      (hS E hE (mem_execCuts_of_prev hn)) j hj hsb).1
  · intro ω s st_in prevCuts hin E hE hn sc d j hj hsb _
    obtain ⟨hC, hCD, hA0, hCsp, c, hS, -⟩ := h σ_exec σ hσ0 hσ_lt H Ic B0 Cθ C₁ ℓ' Ex hF hl
      (fun s => (hs s).trans (min_le_left _ _)) PrivCoord PrivVal P_priv I pSite F Qx ω s st_in prevCuts
      hIB hin
    exact (hR P H rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl PrivCoord PrivVal P_priv I pSite F stageSign s
      ω d (st_in E) _ _ _ hC hCD hA0 hCsp _ _ _ _ c _ hIB ((hs s).trans (min_le_right _ _))
      (hS E hE (mem_execCuts_of_prev hn)) j hj hsb).2

/-- **`FirstStep` and `TrialInRetry` at the band** from the records at one stage. -/
theorem exists_firstRetry_band {Cin : ℝ} (hCin : 0 ≤ Cin) (hsp : 2 * stage0Csp ≤ Cin) {C_pre C_L t₁ : ℝ}
    (hC_L : 0 < C_L) (ht₁ : 0 < t₁)
    (hR : StageRecords (bandRef ha hab hb q hq_lo hq_lt1 Nc hNc) Freedman.BPar (aPass3 Cin) C_pre C_L t₁) :
    ∃ ℓ t₀ : ℝ, 0 < ℓ ∧ 0 < t₀ ∧ ∀ (σ_exec σ : ℝ) (hσ0 : 0 < σ)
      (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b)),
      let P := bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt
      let π := profile3 q hq_lo hq_lt1 exp3_pos
      ∀ (H : HorizonConfig P) (Ic : Incl P) (B0 : ℕ) (Cθ C₁ ℓ' : ℝ) (Ex : ℝ → Prop),
        Facts3 H Ic π B0 Cθ C₁ ℓ' Ex → H.lam ≤ ℓ → (∀ s, H.clock s ≤ t₀) → CpreIn P C_pre →
        ∀ (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
          (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
          (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (I : SchedInp P H)
          (pSite : PrivCoord → Torus3D H.L) (F : SeedFam P_priv I pSite)
          (RL : RunLoc fun s : Fin H.m => sched F (aPass3 Cin) stageSign s) (rad : Fin H.m → ℝ)
          (Qx : FamPred H PrivCoord PrivVal), I.B = Freedman.BPar →
          FirstStep RL rad (bufC Ic π (swCord Freedman.BPar 4096) (swSep q) (ExtraQ π Qx)) C_pre ∧
          ∀ ω (s : Fin H.m) st_in prevCuts,
            bufC Ic π (swCord Freedman.BPar 4096) (swSep q) (ExtraQ π Qx) s ω st_in prevCuts →
            ∀ E ∈ Set.Ioo P.u P.v,
            E ∉ (execCutsM (storedExec RL rad) ω s st_in prevCuts : Set ℝ) →
            let sc := sched F (aPass3 Cin) stageSign s
            let d := sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E
            ∀ j (hj : j < sc.order.length), GapTrans.SoundBefore sc ω d (st_in E) j →
              (d sc.order[j]).accept = false →
              GapAPass.TrialInRetry sc ω d (st_in E) j hj (aPass3 Cin) C_pre := by
  obtain ⟨ℓ₁, u₁, p1, p2, h1⟩ :=
    exists_recordRows_band ha hab hb q hq_lo hq_lt1 Nc hNc hCin hsp hC_L ht₁ hR
  obtain ⟨ℓ₂, u₂, p3, p4, h2⟩ := exists_trialSteps_band ha hab hb q hq_lo hq_lt1 Nc hNc hCin hsp hC_L
  refine ⟨min ℓ₁ ℓ₂, min u₁ u₂, lt_min p1 p3, lt_min p2 p4, ?_⟩
  intro σ_exec σ hσ0 hσ_lt P π H Ic B0 Cθ C₁ ℓ' Ex hF hl hs hCp PrivCoord _ _ PrivVal _ _ P_priv I pSite F
    RL rad Qx hIB
  obtain ⟨r1, r2⟩ := h1 σ_exec σ hσ0 hσ_lt H Ic B0 Cθ C₁ ℓ' Ex hF (hl.trans (min_le_left _ _))
    (fun s => (hs s).trans (min_le_left _ _)) PrivCoord PrivVal P_priv I pSite F RL rad Qx hIB
  obtain ⟨g1, g2⟩ := h2 σ_exec σ hσ0 hσ_lt H Ic B0 Cθ C₁ ℓ' Ex C_pre hF (hl.trans (min_le_right _ _))
    (fun s => (hs s).trans (min_le_right _ _)) hCp PrivCoord PrivVal P_priv I pSite F RL rad Qx hIB
  exact ⟨g1 r1, g2 r2⟩

end Band

end

end Anderson3D.OrdinaryTile.GapAPre
