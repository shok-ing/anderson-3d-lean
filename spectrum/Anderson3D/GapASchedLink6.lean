import Anderson3D.GapASchedLink5
import Anderson3D.GapASchedCuts3

/-!
# Part A, link part 6: the assembled run with the concrete stored data

`stdRun`: the stored run of the concrete schedule with the tile cuts and the stored resets of `stdStored`.
`stdRun_ok`: it satisfies `RunLocOK`, without input.  `stdRun_state_eq`, `stdRun_exSound`: the theorems of
part 5 for this run; no locality input remains.
-/

namespace Anderson3D.GapA.Sched

open Set
open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.Multiscale Anderson3D.SweepReset
open Anderson3D.GapA.Exec Anderson3D.GapLoc Anderson3D.GapBIn Anderson3D.GapCGlue Anderson3D.GapC
open Anderson3D.GapCCore Anderson3D.GapCLegal Anderson3D.GapALegal Anderson3D.GapAReset2
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Multiscale.MasterRepair3
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord]
  [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {privSite : PrivCoord → Torus3D H.L} {I : SchedInp P H}

/-- **The concrete stored run.** -/
abbrev stdRun (F : SeedFam P_priv I privSite) (A_pass : ℝ) (B0 : ℕ) (C c_r D₁ D₂ : ℝ)
    (S0 : Stage0StartData P H) : RunLoc fun s : Fin H.m => sched F A_pass stageSign s :=
  schedRunLoc F A_pass B0 C (stdStored I c_r D₁ D₂) S0

/-- **`RunLocOK` for the concrete stored run**, without input. -/
theorem stdRun_ok (F : SeedFam P_priv I privSite) (A_pass : ℝ) (B0 : ℕ) (C c_r D₁ D₂ : ℝ)
    (S0 : Stage0StartData P H) : RunLocOK (stdRun F A_pass B0 C c_r D₁ D₂ S0) P.u P.v :=
  schedRunLocOK F A_pass B0 C (stdStored_ok I c_r D₁ D₂) S0

variable {F : SeedFam P_priv I privSite} {A_pass K : ℝ} {B0 : ℕ} {C c_r D₁ D₂ : ℝ}
  {S0 : Stage0StartData P H}
  {Ic : Buf0.Incl P} {π : Buf0.Par} {C_ord c_o C₁ : ℝ} {Qf Qfm : FamPred H PrivCoord PrivVal}
  {KS : SweepConsts}
  (hmap : StageMap Ic π C_ord c_o C₁ (recAnd (stdRun F A_pass B0 C c_r D₁ D₂ S0) Qf)
    (recAndM (stdRun F A_pass B0 C c_r D₁ D₂ S0) Qfm)
    (storedExec (stdRun F A_pass B0 C c_r D₁ D₂ S0) (stdRad H K ·.val)))
  (hC₁ : 0 < C₁) (hclk : H.clock 0 ≤ sharpClock P.q C₁)
  (hx : ∀ s : Fin H.m, ¬ s.val + 1 ≤ H.J_clear → ∀ ω st cuts, Qfm (s.val + 1) ω st cuts →
    Qf (s.val + 1) ω st cuts)
  (cellBound : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → ℕ)
  (G : SweepDagData P H P_priv privSite KS)
  {P₀ : ScaleParams} {K₂ α Cθ t₀ : ℝ} (hα : α ≤ rootExp) (hCθ : 0 ≤ Cθ)
  (hK : CoreConsts P₀ (cOut P C) C₁ K₂ Cθ t₀) (N : CoreNumA P₀ α Cθ t₀ H Ic π C_ord c_o) (hC : 0 ≤ C)
  (hS : SecondNear (stdRun F A_pass B0 C c_r D₁ D₂ S0) B0 C K₂
    (bufMidC Ic π C_ord c_o (ExtraQm π C₁ (recAndM (stdRun F A_pass B0 C c_r D₁ D₂ S0) Qfm))))
  (hNx : ∀ ω s hclear pre hb,
    bufC Ic π C_ord c_o (ExtraQ π (recAnd (stdRun F A_pass B0 C c_r D₁ D₂ S0) Qf)) (s.val + 1) ω
    (GapC.commitOfData pre (commitStep3 N.num N.h4 N.rooms
      (commitRun hα hCθ hK N hC (stdRun_ok F A_pass B0 C c_r D₁ D₂ S0) B0 hS) ω s hclear pre hb)).nextState
    (GapC.commitOfData pre (commitStep3 N.num N.h4 N.rooms
      (commitRun hα hCθ hK N hC (stdRun_ok F A_pass B0 C c_r D₁ D₂ S0) B0 hS) ω s hclear pre hb)).stageCuts)
  (hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal,
    bufC Ic π C_ord c_o (ExtraQ π (recAnd (stdRun F A_pass B0 C c_r D₁ D₂ S0) Qf)) 0 ω
      (initStageState P H S0) S0.initCuts)
  (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite
    (swOfF (storedB2 (stdRun_ok F A_pass B0 C c_r D₁ D₂ S0) hmap hC₁ hclk hx cellBound G).toSweepProbData
      (storedB2 (stdRun_ok F A_pass B0 C c_r D₁ D₂ S0) hmap hC₁ hclk hx cellBound G).toFamSweep
      (FamCommit.ofData _ _ (commitStep3 N.num N.h4 N.rooms
        (commitRun hα hCθ hK N hC (stdRun_ok F A_pass B0 C c_r D₁ D₂ S0) B0 hS)) hNx) S0 hbuf0))

/-- **The state of the assembled run is `exState` of the concrete stored run**, off its final cuts. -/
theorem stdRun_state_eq (ω : FullOmega H.L H.m PrivCoord PrivVal) (k : ℕ) (hk : k ≤ H.m) {E : ℝ}
    (hE : E ∈ Ioo P.u P.v)
    (hn : E ∉ repairedFinalCuts P H S0
      (inputsOfF (storedB2 (stdRun_ok F A_pass B0 C c_r D₁ D₂ S0) hmap hC₁ hclk hx cellBound G).toSweepProbData
        (storedB2 (stdRun_ok F A_pass B0 C c_r D₁ D₂ S0) hmap hC₁ hclk hx cellBound G).toFamSweep _
        S0 hbuf0 ht) ω) :
    (repairedRun P H S0
        (inputsOfF (storedB2 (stdRun_ok F A_pass B0 C c_r D₁ D₂ S0) hmap hC₁ hclk hx cellBound G).toSweepProbData
          (storedB2 (stdRun_ok F A_pass B0 C c_r D₁ D₂ S0) hmap hC₁ hclk hx cellBound G).toFamSweep _
          S0 hbuf0 ht) ω k hk).state E =
        exState (stdRun F A_pass B0 C c_r D₁ D₂ S0) P.u P.v (resetRoot (stdRad H K ·.val))
          (resetRoot (coreRad H K₂ ·.val)) (initStageState P H S0 E) E ω k ∧
      ClearGood (stdRun F A_pass B0 C c_r D₁ D₂ S0) P.u P.v E k ω :=
  storedRun_state_eq (stdRun_ok F A_pass B0 C c_r D₁ D₂ S0) hmap hC₁ hclk hx cellBound G hα hCθ hK N hC B0
    hS hNx S0 hbuf0 ht (fun _ => rfl) ω k hk hE hn

/-- **`ExSound` for the concrete stored run**, from the soundness of the stored decisions for buffered
entering families. -/
theorem stdRun_exSound
    (hs : ∀ ω (s : Fin H.m) st_in prevCuts,
      bufC Ic π C_ord c_o (ExtraQ π (recAnd (stdRun F A_pass B0 C c_r D₁ D₂ S0) Qf)) s ω st_in prevCuts →
      ∀ E ∈ Ioo P.u P.v,
        E ∉ (execCutsM (storedExec (stdRun F A_pass B0 C c_r D₁ D₂ S0) (stdRad H K ·.val)) ω s st_in
          prevCuts : Set ℝ) →
        SoundPrefixes (sched F A_pass stageSign s) ω
          (sweepDec ((stdRun F A_pass B0 C c_r D₁ D₂ S0).sweep s) P.u P.v ω
            (runPair (stdRun F A_pass B0 C c_r D₁ D₂ S0) P.u P.v ω s.val) E) (st_in E)) :
    ExSound (stdRun F A_pass B0 C c_r D₁ D₂ S0) (resetRoot (stdRad H K ·.val))
      (resetRoot (coreRad H K₂ ·.val)) (initStageState P H S0)
      (repairedFinalCuts P H S0
        (inputsOfF (storedB2 (stdRun_ok F A_pass B0 C c_r D₁ D₂ S0) hmap hC₁ hclk hx cellBound G).toSweepProbData
          (storedB2 (stdRun_ok F A_pass B0 C c_r D₁ D₂ S0) hmap hC₁ hclk hx cellBound G).toFamSweep _
          S0 hbuf0 ht)) :=
  storedRun_exSound (stdRun_ok F A_pass B0 C c_r D₁ D₂ S0) hmap hC₁ hclk hx cellBound G hα hCθ hK N hC B0
    hS hNx S0 hbuf0 ht (fun _ => rfl) hs

end

end Anderson3D.GapA.Sched
