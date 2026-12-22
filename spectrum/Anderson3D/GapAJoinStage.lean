import Anderson3D.GapAJoinFirst

/-!
# `StageIn.sweepEnd` from the row side, the form side and the geometry

`stage_sweepEnd` gives the field `sweepEnd` of `GapA.Exec.StageIn` at every energy off the new cuts.
`JoinIn` collects what the modules on the rows, on the forms and on the geometry export at one energy;
it says nothing about the buffers, the core or the rooms of the first reset.
-/

namespace Anderson3D.GapAJoin

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapALegalForm Anderson3D.Buf0 Anderson3D.GapAReset2
open Anderson3D.GapA.Exec Anderson3D.GapCLegal Anderson3D.FullAssemblyRepaired3
open Anderson3D.Stage0Discharge Anderson3D.GapCForm
open Anderson3D.Multiscale Anderson3D.Multiscale.MasterRepair3
open AndersonTools

noncomputable section

/-- **Exports of the row, form and geometry sides at one energy.** `Chi` is the broad constant of the
entering state, `e` the size of the form errors, `C_ρ₀` the cap of the second-row constant. -/
structure JoinIn {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {s : ℕ}
    (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k) (st0 : GlobalStageState H.L)
    (Sc : InstallScales) (C_ρ₀ Chi e : ℝ) : Prop where
  /-- Installation geometry (`GapC.Geo.ordInstall_sweepEndM`). -/
  ord : OrdInstall H.L Sc (s + 1) st0.terminalSet (sweepEndM sch ω d st0).terminalSet
  /-- Row sweep (`RunInputs`, `RowSmall`). -/
  rows : ∃ (K : RowConst) (R : RunConst) (Rd : ℕ) (H_in C_in : ℝ),
    RunInputs sch ω d st0 K R 4096 Rd H_in C_in ∧ RowTails K R Rd ∧ K.C_ρ ≤ C_ρ₀
  /-- Form side: conversion constants, energy records, records of the kernel. -/
  forms : ∃ c : SiteConst, SiteFit P H s c e ∧
    EnergyRecords P st0 (sweepN sch d) (sweepSeq sch ω d st0) Chi ((P.c_r / P.C_A) ^ 2) e ∧
    KernelRecords P st0 (sweepN sch d) (sweepSeq sch ω d st0) (c.ηc (H.clock s))
  /-- Tested regions of one colour are disjoint. -/
  tests : ∀ k < sch.order.length, ∀ k' < sch.order.length, k ≠ k' →
    runCol sch k = runCol sch k' → Disjoint (runTest sch d k) (runTest sch d k')
  /-- The energy is no pole of the terminal block. -/
  pole : st0.E ∉ termPoles (sweepEndM sch ω d st0)

/-- **The field `sweepEnd` of `StageIn`.** -/
theorem stage_sweepEnd
    (c_r c_A C_A M_aux C_r C_met C_sp C_br C₀ C_D κ_sw γ C_e C₁ C₁' : ℝ)
    (hcr : 0 < c_r) (hcA : 0 < c_A) (hCA : 0 ≤ C_A) (hMa : 0 ≤ M_aux) (hCr : 0 ≤ C_r)
    (hCm : 0 ≤ C_met) (hCsp : 0 ≤ C_sp) (hCbr : 0 ≤ C_br) (hC₀ : 1 ≤ C₀) (hCD : 0 ≤ C_D)
    (hκ0 : 0 ≤ κ_sw) (hκ : κ_sw < 3 / 4) (hγ : 0 < γ) (hCe : 0 ≤ C_e) (hC₁ : 10 * C_e ≤ C₁)
    (hC₁' : C₁ < C₁') :
    ∃ C_b : ℝ, 1 ≤ C_b ∧
      ∀ (P : ScaleParams) (H : HorizonConfig P) (ρ_sw : ℝ), c_r ≤ P.c_r → c_A ≤ P.c_A →
        P.C_A ≤ C_A → P.M_aux ≤ M_aux → P.C_r ≤ C_r → P.C_met ≤ C_met → P.C_sp ≤ C_sp →
        P.C_broad ≤ C_br → H.clock 0 ≤ sharpClock P.q C₁' → kappaSw P.q ≤ κ_sw →
        P.ρ_shift - capGain P.w P.ρ_shift ≤ ρ_sw → ρ_sw + γ ≤ P.ρ_shift →
        WeightRoom P → 2 * stage0Csharp (bandDelta P.u P.v) ≤ P.C_sharp →
        ∀ (I : Incl P) (π : Par) (C_ord c_o α Cθ : ℝ) (PrivCoord : Type) (PrivVal : PrivCoord → Type)
          (Qx : FamPred H PrivCoord PrivVal) (D : ExecDataM P H PrivCoord PrivVal)
          (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
          (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ),
          α ≤ Freedman.aStarPar / 2 → 5 * C_b ≤ Cθ →
          SigmaSmall P H π → AllRooms P H I π s (budget3 H α Cθ s) → budget3 H α Cθ s ≤ 1 →
          P.C_ell * Real.sqrt (P.w * H.clock s) ≤ budget3 H α Cθ s →
          InstallNumerics P H (stdScales H C_ord c_o) → RowClock P (H.clock s) →
          SchedOK D ω s → bufC I π C_ord c_o (ExtraQ π Qx) s ω st_in prevCuts →
          (∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
            TrialsCommitted (D.sched s) ω (D.dec ω s st_in E) (st_in E)) →
          (∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
            JoinIn (D.sched s) ω (D.dec ω s st_in E) (st_in E) (stdScales H C_ord c_o)
              (C_r + C_r / c_A) ((BfSplice P H I π s).C_broad s) (C_e * formClk (H.clock s))) →
          ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
            Nonempty (SweepEndIn P H I π (stdScales H C_ord c_o) s (st_in E)
              (execSweepStateM D ω s st_in E) (coreMG joinΛ c_A C_r) joinΛ (C_r + C_r / c_A) κ_sw ρ_sw
              C₁ C₀ C_D (budget3 H α Cθ s)) := by
  obtain ⟨C_b, hCb, Hc⟩ := sweepEndIn_of_inputs c_r c_A C_A M_aux C_r C_met C_sp C_br C₀ C_D κ_sw γ
    C_e C₁ C₁' hcr hcA hCA hMa hCr hCm hCsp hCbr hC₀ hCD hκ0 hκ hγ hCe hC₁ hC₁'
  refine ⟨C_b, hCb, ?_⟩
  intro P H ρ_sw g1 g2 g3 g4 g5 g6 g7 g8 hcl hκP hρlo hγP hW hSh I π C_ord c_o α Cθ PrivCoord PrivVal Qx
    D ω s st_in prevCuts hα hCθ hS hR hε1 hεd hNum hRC hO hin hcom hJ E hE hn
  have hF : FamRegular s.val ω st_in prevCuts := hin.1.2
  have hn' := mem_execCuts_of_prev hn
  have hbB := hin.1.1 E hE hn'
  have hb : BufferedLegal P H (BfSplice P H I π s) s (fullOmegaTrueSign ω) (st_in E) :=
    splice_input hbB.1.buf
  have hT := sweepTruth_of_entry (D.sched s) ω hS.sweep hbB.1.buf hO.rule hO.seed
    (hF.sign_cons E hE hn') (hin.2.aux E hE hn')
  obtain ⟨O, hOK, hsite⟩ := sweep_outcome_of_entry (D.sched s) ω (D.dec ω s st_in E) hS.sweep
    hO.valid (hcom E hE hn) hb hO.rule hO.seed (hF.sign_cons E hE hn') (hin.2.aux E hE hn')
    (four_lam_le H I (sweepKc_nonneg P) hS.core s (s + 1))
    (hεd.trans (by linarith [hR.splice.M_aux]))
  obtain ⟨hOI, ⟨K, R, Rd, H_in, C_in, hRI, hRT, hKρ⟩, ⟨c, hc, hEn, hKn⟩, htest, hpole⟩ := hJ E hE hn
  exact Hc P H ρ_sw g1 g2 g3 g4 g5 g6 g7 g8 hcl hκP hρlo hγP hW hSh hS.sweep hS.A1 I π
    (stdScales H C_ord c_o) s (budget3 H α Cθ s) (sweepKc P) s.isLt hR hε1
    (budget_covers H hα (zero_le_one.trans hCb) hCθ s) (sweepKc_nonneg P) hS.core hNum _ (D.sched s) ω
    (D.dec ω s st_in E) (st_in E) _ _ (fullOmegaTrueSign ω) hO.valid hT (hcom E hE hn) hbB
    (hin.2.sharp E hE hn') O hOK hsite hOI K R Rd H_in C_in hRI hRT hRC hKρ htest c hc hEn hKn hpole

end

end Anderson3D.GapAJoin
