import Anderson3D.GapAPreStage
import Anderson3D.GapAPreCapsRun
import Anderson3D.GapALegalRowEta
import Anderson3D.GapARetryTile
import Anderson3D.GapCGlueTwoPass

/-!
# Part A, prefix legality: joint smallness at the band parameters, and the trial inputs

One choice for all tiles: `A_pass = aPass3 Cin`, `B = BPar`, `η = etaB a b`, `R₀ = C_r + 1`,
`Rv = C_r + 2`, `K = rowK (rowParOf P (schedC B) (rowCD P) A_pass) t`. The thresholds for `λ` and the clock
depend on `a, b, q, Nc, Cin` and the form constant `C_L` only.

* **`exists_tileFits_band`**: `TileFits` for every scheduled tile, first trial and retry.
* **`exists_stageStart_band`**: `StageStart` and `FormSmall` along every buffered entering family.
* `FirstRecords`, `RetryRecordsRow`: the energy records at good prefixes, where the prestate condition may
  be used at the good prefixes before.
* **`exists_trialSteps_band`**: `GapCGlue.FirstStep` and `TrialInRetry` from these records.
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
open Filter Topology

noncomputable section

/-! ## 1. The records -/

section Defs

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord]
  [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {pSite : PrivCoord → Torus3D H.L} {I : SchedInp P H} {F : SeedFam P_priv I pSite} {A_pass : ℝ}

/-- **Energy records of the first trials** along the entering families of `B`, at good prefixes. The error
is `C_L t^(aStar/2)`. -/
def FirstRecords (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (rad : Fin H.m → ℝ)
    (B : FamPred H PrivCoord PrivVal) (C_pre C_L : ℝ) : Prop :=
  ∀ ω (s : Fin H.m) st_in prevCuts, B s ω st_in prevCuts → ∀ E ∈ Set.Ioo P.u P.v,
    E ∉ (execCutsM (storedExec RL rad) ω s st_in prevCuts : Set ℝ) →
    let sc := sched F A_pass stageSign s
    let d := sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E
    ∀ j (hj : j < sc.order.length), GapTrans.SoundBefore sc ω d (st_in E) j →
      TrialRecordsStep F A_pass stageSign s ω d (st_in E) j (sc.cfg sc.order[j])
        (stageSign (prefixAccM sc ω d (st_in E) j).st) (prefixAccM sc ω d (st_in E) j).st C_pre
        (C_L * formClk (H.clock s))

/-- **Energy records of the retries** at the rejected positions, at good prefixes. -/
def RetryRecordsRow (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (rad : Fin H.m → ℝ)
    (B : FamPred H PrivCoord PrivVal) (C_pre C_L : ℝ) : Prop :=
  ∀ ω (s : Fin H.m) st_in prevCuts, B s ω st_in prevCuts → ∀ E ∈ Set.Ioo P.u P.v,
    E ∉ (execCutsM (storedExec RL rad) ω s st_in prevCuts : Set ℝ) →
    let sc := sched F A_pass stageSign s
    let d := sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E
    ∀ j (hj : j < sc.order.length), GapTrans.SoundBefore sc ω d (st_in E) j →
      (d sc.order[j]).accept = false →
      TrialRecordsStep F A_pass stageSign s ω d (st_in E) j (sc.retryCfg sc.order[j])
        (stageSign (rollbackM sc (prefixAccM sc ω d (st_in E) j) sc.order[j]))
        (rollbackM sc (prefixAccM sc ω d (st_in E) j) sc.order[j]) C_pre (C_L * formClk (H.clock s))

end Defs

/-! ## 2. The band -/

section Band

variable {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1)
  (Nc : ℕ) (hNc : 1 ≤ Nc)

lemma aPass3_pair {Cin : ℝ} (hsp : 2 * stage0Csp ≤ Cin) (hCin : 0 ≤ Cin) :
    (2 * (2 * stage0Csp) + 1) / min (1 / 2 : ℝ) 1 ≤ aPass3 Cin :=
  (div_le_div_of_nonneg_right (by linarith) (by norm_num)).trans (aPass3_row hCin).2

/-- **`TileFits` for every scheduled tile of the band**, first trial (`aux = false`) and retry
(`aux = true`), for one `RowConst` and one `η`. -/
theorem exists_tileFits_band {Cin : ℝ} (hCin : 0 ≤ Cin) (hsp : 2 * stage0Csp ≤ Cin) :
    ∃ ℓ t₀ : ℝ, 0 < ℓ ∧ 0 < t₀ ∧ ∀ (σ_exec σ : ℝ) (hσ0 : 0 < σ)
      (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b)),
      let P := bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt
      ∀ (H : HorizonConfig P) (I : SchedInp P H) (hC : 0 ≤ schedC I.B) (hCD : 0 ≤ rowCD P)
        (hA0 : 0 ≤ aPass3 Cin) (hCsp : 0 ≤ P.C_sp),
        I.B = Freedman.BPar → H.lam ≤ ℓ → (∀ s, H.clock s ≤ t₀) → ∀ (s : Fin H.m)
        (k : Fin (I.grid s).nT) (aux : Bool),
        TileFits (I.cfg s k aux)
          (rowK (rowParOf P (schedC I.B) (rowCD P) (aPass3 Cin) hC hCD hA0) (clkOf H s.val))
          (rowR (rowParOf P (schedC I.B) (rowCD P) (aPass3 Cin) hC hCD hA0) CH_nn hCsp (clkOf H s.val))
          (aPass3 Cin) (P.C_A + 2) (P.C_r + 2) (etaB a b) := by
  have hA := aPass3_ge_one hCin
  have hA0' : 0 ≤ aPass3 Cin := zero_le_one.trans hA
  have hC₀ : 0 ≤ schedC Freedman.BPar := zero_le_one.trans (one_le_schedC _)
  have hCr := CrB_nn
  have hsp0 : (0 : ℝ) ≤ 2 * stage0Csp := by unfold stage0Csp stage0Cdec; norm_num
  set P₀ := bandRef ha hab hb q hq_lo hq_lt1 Nc hNc with hP₀
  obtain ⟨ℓ, hℓ, Ex, hEx, h⟩ := exists_tile_small Freedman.BPar (C0 := 2 + 3) (R₀ := CrB + 1)
    (R := CrB + 2) hA0' (by norm_num) (by linarith) (by linarith) (etaB_pos ha hab hb) (etaB_le a b)
  obtain ⟨t₁, h1, -, hrow⟩ := exists_rowSmall P₀ (schedC Freedman.BPar) (aPass3 Cin) hC₀ hA0' hsp0
  obtain ⟨t₂, h2, hclk⟩ := exists_tileClock P₀.d_col P₀.Nc (schedC Freedman.BPar) (aPass3 Cin)
    P₀.hd_col_pos hC₀ hA0'
  obtain ⟨t₃, h3, hE⟩ := exists_clock_of_eventually hEx
  refine ⟨min ℓ 1, min (min t₁ t₂) t₃, lt_min hℓ one_pos, lt_min (lt_min h1 h2) h3, ?_⟩
  intro σ_exec σ hσ0 hσ_lt P H I hC hCD hA0 hCsp hIB hl hs s k aux
  have k1 := (hs s).trans ((min_le_left _ _).trans (min_le_left _ _))
  have k2 := (hs s).trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨c1, -, c3⟩ := h P rfl rfl rfl H (hl.trans (min_le_left _ _)) fun s =>
    hE _ (H.clock_pos s) ((hs s).trans (min_le_right _ _))
  obtain ⟨c4, c5, -⟩ := c3 (I.cfg s k aux) hIB.le
  have key : ∀ B : ℕ, I.B = B → ∀ hB : 0 ≤ schedC B,
      RowSmall (rowParOf P (schedC B) (rowCD P) (aPass3 Cin) hB hCD hA0) CH_nn hCsp (clkOf H s.val) →
      RowSmall (rowParOf P (schedC I.B) (rowCD P) (aPass3 Cin) hC hCD hA0) CH_nn hCsp
        (clkOf H s.val) := by
    rintro _ rfl _ h; exact h
  exact tileFits_sched (key _ hIB hC₀ (hrow P H s.val hCsp rfl rfl rfl rfl rfl rfl k1))
    (by rw [hIB]; exact hclk P _ rfl rfl (H.clock_pos s) k2) hA (aPass3_row hCin).1 (aPass3_pair hsp hCin)
    (rowCD_ge H s.val (hl.trans (min_le_right _ _))) c1 k aux c4 c5

/-- **`StageStart` and `FormSmall` at the band**, along every buffered entering family. -/
theorem exists_stageStart_band {Cin : ℝ} (hCin : 0 ≤ Cin) (hsp : 2 * stage0Csp ≤ Cin) {C_L : ℝ}
    (hC_L : 0 < C_L) :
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
          (Qx : FamPred H PrivCoord PrivVal) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
          (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ), I.B = Freedman.BPar →
          bufC Ic π (swCord Freedman.BPar 4096) (swSep q) (ExtraQ π Qx) s ω st_in prevCuts →
          ∃ (hC : 0 ≤ schedC I.B) (hCD : 0 ≤ rowCD P) (hA0 : 0 ≤ aPass3 Cin) (hCsp : 0 ≤ P.C_sp)
            (c : SiteConst),
            (∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) →
              StageStart F (aPass3 Cin) stageSign s ω (st_in E) (rowCD P) (P.C_r + 1) (P.C_r + 2)
                (etaB a b) hC hCD hA0 hCsp (fullOmegaTrueSign ω) (planSign ω s) (planSign ω (s + 1))
                (fullOmegaTrueSign ω) c (C_L * formClk (H.clock s))) ∧
            C_L * formClk (H.clock s) ≤ H.clock s ^ Freedman.kPar ∧
            C_L * formClk (H.clock s) ≤ 1 / 2 ∧
            ∀ k aux, FormSmall (I.cfg s k aux) c.εc (C_L * formClk (H.clock s)) := by
  have hA := aPass3_ge_one hCin
  have hCr := CrB_nn
  have hsp0 : (0 : ℝ) ≤ 2 * stage0Csp := by unfold stage0Csp stage0Cdec; norm_num
  obtain ⟨ℓ₁, hℓ₁, Ex₁, hEx, h⟩ := exists_tile_small Freedman.BPar (C0 := 2 + 3) (R₀ := CrB + 1)
    (R := CrB + 2) (zero_le_one.trans hA) (by norm_num) (by linarith) (by linarith)
    (etaB_pos ha hab hb) (etaB_le a b)
  obtain ⟨t₁, h1, hE⟩ := exists_clock_of_eventually hEx
  obtain ⟨ℓ₂, t₂, hℓ₂, h2, hst⟩ := exists_stageStart (bandRef ha hab hb q hq_lo hq_lt1 Nc hNc)
    Freedman.BPar (aPass3 Cin) hA hsp0 hC_L
  refine ⟨min ℓ₁ ℓ₂, min t₁ t₂, lt_min hℓ₁ hℓ₂, lt_min h1 h2, ?_⟩
  intro σ_exec σ hσ0 hσ_lt P π H Ic B0 Cθ C₁ ℓ' Ex hF hl hs PrivCoord _ _ PrivVal _ _ P_priv I pSite F
    Qx ω s st_in prevCuts hIB hin
  obtain ⟨c1, c2, c3⟩ := h P rfl rfl rfl H (hl.trans (min_le_left _ _)) fun s =>
    hE _ (H.clock_pos s) ((hs s).trans (min_le_left _ _))
  exact hst P H rfl rfl rfl rfl rfl rfl rfl rfl (aPass3_row hCin).1 (aPass3_pair hsp hCin)
    (hl.trans (min_le_right _ _)) Ic π PrivCoord PrivVal P_priv I pSite F Qx ω s st_in prevCuts _
    (etaB a b) hIB ((hs s).trans (min_le_right _ _)) c1 c2 (fun k aux => c3 (I.cfg s k aux) hIB.le)
    (etaB_margin ha hab hb q hq_lo hq_lt1 Nc hNc exp3_pos σ hσ0
      (hσ_lt.trans_le (min_le_right _ _))) hF.small.sweep (by rw [hIB]; exact hF.install)
    (by rw [hIB]; exact hF.sweepClock) (by rw [hIB]; exact hin)

/-- **The two trial inputs from the energy records.** `FirstStep` for the first trial, `TrialInRetry` for
the retry of a rejected tile. All other conditions hold below `ℓ` and `t₀`, which are chosen before
`σ`, the horizon, the stage, the tile and the state, and do not depend on `C_pre`. -/
theorem exists_trialSteps_band {Cin : ℝ} (hCin : 0 ≤ Cin) (hsp : 2 * stage0Csp ≤ Cin) {C_L : ℝ}
    (hC_L : 0 < C_L) :
    ∃ ℓ t₀ : ℝ, 0 < ℓ ∧ 0 < t₀ ∧ ∀ (σ_exec σ : ℝ) (hσ0 : 0 < σ)
      (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b)),
      let P := bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt
      let π := profile3 q hq_lo hq_lt1 exp3_pos
      ∀ (H : HorizonConfig P) (Ic : Incl P) (B0 : ℕ) (Cθ C₁ ℓ' : ℝ) (Ex : ℝ → Prop) (C_pre : ℝ),
        Facts3 H Ic π B0 Cθ C₁ ℓ' Ex → H.lam ≤ ℓ → (∀ s, H.clock s ≤ t₀) → CpreIn P C_pre →
        ∀ (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
          (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
          (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (I : SchedInp P H)
          (pSite : PrivCoord → Torus3D H.L) (F : SeedFam P_priv I pSite)
          (RL : RunLoc fun s : Fin H.m => sched F (aPass3 Cin) stageSign s) (rad : Fin H.m → ℝ)
          (Qx : FamPred H PrivCoord PrivVal), I.B = Freedman.BPar →
          (FirstRecords RL rad (bufC Ic π (swCord Freedman.BPar 4096) (swSep q) (ExtraQ π Qx)) C_pre C_L →
            FirstStep RL rad (bufC Ic π (swCord Freedman.BPar 4096) (swSep q) (ExtraQ π Qx)) C_pre) ∧
          (RetryRecordsRow RL rad (bufC Ic π (swCord Freedman.BPar 4096) (swSep q) (ExtraQ π Qx))
              C_pre C_L →
            ∀ ω (s : Fin H.m) st_in prevCuts,
              bufC Ic π (swCord Freedman.BPar 4096) (swSep q) (ExtraQ π Qx) s ω st_in prevCuts →
              ∀ E ∈ Set.Ioo P.u P.v,
              E ∉ (execCutsM (storedExec RL rad) ω s st_in prevCuts : Set ℝ) →
              let sc := sched F (aPass3 Cin) stageSign s
              let d := sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E
              ∀ j (hj : j < sc.order.length), GapTrans.SoundBefore sc ω d (st_in E) j →
                (d sc.order[j]).accept = false →
                GapAPass.TrialInRetry sc ω d (st_in E) j hj (aPass3 Cin) C_pre) := by
  obtain ⟨ℓ, t₀, hℓ, ht₀, h⟩ := exists_stageStart_band ha hab hb q hq_lo hq_lt1 Nc hNc hCin hsp hC_L
  refine ⟨ℓ, t₀, hℓ, ht₀, ?_⟩
  intro σ_exec σ hσ0 hσ_lt P π H Ic B0 Cθ C₁ ℓ' Ex C_pre hF hl hs hCp PrivCoord _ _ PrivVal _ _ P_priv I
    pSite F RL rad Qx hIB
  constructor
  · intro hR ω s st_in prevCuts hin E hE hn sc d j hj hb
    obtain ⟨hC, hCD, hA0, hCsp, c, hS, g1, g2, hsm⟩ := h σ_exec σ hσ0 hσ_lt H Ic B0 Cθ C₁ ℓ' Ex hF hl hs
      PrivCoord PrivVal P_priv I pSite F Qx ω s st_in prevCuts hIB hin
    have hSt := hS E hE (mem_execCuts_of_prev hn)
    have hB := beforeIn_of_sound hSt hb
    have hD := siteData_stage hSt.stage.legal hSt.stage.stage hSt.fit
    have hsame : (ofAcc (H.clock s.val) (prefixAccM sc ω d (st_in E) j).st
        (prefixAccM sc ω d (st_in E) j).mass).Same (ofAcc (H.clock s.val)
          (prefixAccM sc ω d (st_in E) j).st (prefixAccM sc ω d (st_in E) j).mass) :=
      ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
    exact trialIn_main hSt.stage hB hj hSt.fit hCp (hsm sc.order[j] false)
      (trialRecords_of_step hSt.stage hB hj (tileEntry_main hSt.stage hB hj) hSt.fit
        (slotsFresh_main hB hj hD) hsame hCp (hsm sc.order[j] false)
        (hR ω s st_in prevCuts hin E hE hn j hj hb))
  · intro hR ω s st_in prevCuts hin E hE hn sc d j hj hb hrej
    obtain ⟨hC, hCD, hA0, hCsp, c, hS, g1, g2, hsm⟩ := h σ_exec σ hσ0 hσ_lt H Ic B0 Cθ C₁ ℓ' Ex hF hl hs
      PrivCoord PrivVal P_priv I pSite F Qx ω s st_in prevCuts hIB hin
    have hSt := hS E hE (mem_execCuts_of_prev hn)
    have hB := beforeIn_of_sound hSt hb
    have hD := siteData_stage hSt.stage.legal hSt.stage.stage hSt.fit
    exact GapARetry.trialIn_retry hSt.stage hB hj hSt.fit hCp
      (mul_nonneg hC_L.le (Real.rpow_nonneg (H.clock_pos s).le _)) g2 g1 g1
      (trialRecords_of_step hSt.stage hB hj (tileEntry_retry hSt.stage hB hj) hSt.fit
        (GapARetry.slotsFresh_retry hB hj hD) (same_markPending _ _ _ _) hCp
        (hsm sc.order[j] true) (hR ω s st_in prevCuts hin E hE hn j hj hb hrej))

end Band

end

end Anderson3D.OrdinaryTile.GapAPre
