import Anderson3D.GapASchedLink2
import Anderson3D.GapAExec2Conc
import Anderson3D.GapAExec2Stored
import Anderson3D.GapCGlueCore

/-!
# Part A, link 3: the one-step equations for the assembled run, and soundness on the exact run

* `recConst_of_recQm`: `RecConst` at the node cuts of the stored run, from the buffer clause `RecQm`.
* `sweep_follows`: the sweep output of the run of `execB2 (storedExec D rad)` is the execution.
* `runFollows_of_commit`: `RunFollows` for every commit family which installs `clrV`, fails `clrF` at the
  node cuts of the stored run and stores `mid2Val`.
* `exSound_of_runSound`: soundness of the stored decisions on `exState`, from `RunSound` on the run.
-/

namespace Anderson3D.GapA.Sched

open Set
open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.Multiscale Anderson3D.SweepReset
open Anderson3D.GapA.Exec Anderson3D.GapLoc Anderson3D.GapBIn Anderson3D.GapCGlue Anderson3D.GapC
open Anderson3D.GapALegal Anderson3D.GapCLegal Anderson3D.FullAssemblyRepaired3
open Anderson3D.Multiscale.MasterRepair3
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

section Clause

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type}
  {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}

omit [Fintype PrivCoord] [DecidableEq PrivCoord] in
/-- **`RecConst` at the node cuts of the stored run**, for every output which carries its records. -/
theorem recConst_of_recQm {D : RunLoc sch} (hD : RunLocOK D P.u P.v)
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m}
    {pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val}
    (h : RecQm D (s.val + 1) ω pre.nextState pre.stageCuts) :
    RecConst pre (nodeOf s (midPair D P.u P.v ω s (runPair D P.u P.v ω s.val)).1) :=
  recConst_of_rec (midPair_const ω hD s (runPair_const ω hD s.val)) (h s rfl).1

end Clause

/-! ## Soundness on the exact run -/

section Sound

variable {S0 : Stage0StartData P H} {J : RepairedStageReplayInputs P H} {I : SchedInp P H}
  {F : SeedFam J.P_priv I J.privSite} {A_pass : ℝ} {signOf : GlobalStageState H.L → Torus3D H.L → Bool}
  {D : RunLoc fun s : Fin H.m => sched F A_pass signOf s} {R : RunCommitData P H S0 J}
  {rad b : Fin H.m → ℝ} {B0 : ℕ} {C0 : ℝ}

/-- **Soundness of the stored decisions on the exact run**, off the final cuts of the run. -/
theorem exSound_of_runSound (hD : RunLocOK D P.u P.v) (hR : RunFollows R D rad b B0 C0)
    (h0 : ∀ E ∈ Ioo P.u P.v, E ∉ S0.initCuts →
      HasRec (initStageState P H S0 E) (fun x => ⟨eraseExact (D.r0 E x), 1, false⟩))
    (hS : RunSound F A_pass signOf
      (fun ω s _ E => sweepDec (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) E) S0)
    (ω : FullOmega H.L H.m J.PrivCoord J.PrivVal) (s : Fin H.m) {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hn : E ∉ repairedFinalCuts P H S0 J ω) :
    SoundPrefixes (sched F A_pass signOf s) ω
      (sweepDec (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) E)
      (exState D P.u P.v (resetRoot rad) (resetRoot b) (initStageState P H S0 E) E ω s.val) := by
  rw [← (repairedRun_state_eq_final hD hR h0 ω s.val s.isLt.le hE hn).1]
  exact hS ω s.val s.isLt E hE fun h =>
    hn (final_cuts_sub (S0 := S0) (I := J) (s.val + 1) s.isLt (runSweepOut_cuts_sub ω s.val s.isLt h))

end Sound

/-! ## The assembled run -/

section Assembled

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
  {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}
  {KS : SweepConsts} {Buf BufMid : FamPred H PrivCoord PrivVal}
  (X : GapA.SweepExecutionB2 P H PrivCoord PrivVal P_priv privSite KS Buf BufMid)
  (CM : FamCommit P H PrivCoord PrivVal Buf BufMid) (S0 : Stage0StartData P H)
  (hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal, Buf 0 ω (initStageState P H S0) S0.initCuts)
  (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite
    (swOfF X.toSweepProbData X.toFamSweep CM S0 hbuf0))

/-- **The sweep output of the assembled run is the stored execution**, if the two-level sweep execution
returns `execNextM (storedExec D rad)`. -/
theorem sweep_follows (D : RunLoc sch) (rad : Fin H.m → ℝ)
    (hX : ∀ ω s st_in prevCuts hleg hb E, (GapA.sweepTransitionB2 X ω s st_in prevCuts hleg hb).nextState E =
      execNextM (storedExec D rad) ω s st_in E)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (E : ℝ) :
    (outAt S0 (inputsOfF X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht) ω s).nextState E =
      execNextM (storedExec D rad) ω s (repairedRun P H S0
        (inputsOfF X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht) ω s.val s.isLt.le).state E := by
  unfold outAt
  rw [runSweepOut_eq_famRun X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht ω s.val s.isLt,
    repairedRun_eq_famRun X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht ω s.val s.isLt.le]
  exact hX ω s _ _ _ _ E

end Assembled

section Commit

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
  {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}
  {KS : SweepConsts} {D : RunLoc sch} {rad : Fin H.m → ℝ}
  {Ic : Buf0.Incl P} {π : Buf0.Par} {C_ord c_o : ℝ} {Buf Qm : FamPred H PrivCoord PrivVal}
  (X : GapA.SweepExecutionB2 P H PrivCoord PrivVal P_priv privSite KS Buf (bufMidC Ic π C_ord c_o Qm))
  {ε : ℕ → ℝ} (hNum : InstallNumerics P H (stdScales H C_ord c_o)) (h4 : H.clock 0 ≤ 1 / 4)
  (hRo : ∀ s, Buf0.AllRooms P H Ic π s (ε s)) (D3 : CommitFamily3 Ic π C_ord c_o Qm ε)
  (hNx : ∀ ω s hclear pre hb, Buf (s.val + 1) ω
    (GapC.commitOfData pre (commitStep3 hNum h4 hRo D3 ω s hclear pre hb)).nextState
    (GapC.commitOfData pre (commitStep3 hNum h4 hRo D3 ω s hclear pre hb)).stageCuts)
  (S0 : Stage0StartData P H)
  (hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal, Buf 0 ω (initStageState P H S0) S0.initCuts)
  (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite
    (swOfF X.toSweepProbData X.toFamSweep
      (FamCommit.ofData _ _ (commitStep3 hNum h4 hRo D3) hNx) S0 hbuf0))

/-- **`RunFollows` for the assembled run.**  Inputs: the sweep execution returns
`execNextM (storedExec D rad)`; the stored clearing data are those of the heat step; the commit family
installs `clrV`, fails `clrF` at the node cuts of the stored run, contains `clrCuts`, and uses the ball
radius `b s` and the stored vector `mid2Val`. -/
theorem runFollows_of_commit {B0 : ℕ} {C : ℝ}
    (hX : ∀ ω s st_in prevCuts hleg hb E, (GapA.sweepTransitionB2 X ω s st_in prevCuts hleg hb).nextState E =
      execNextM (storedExec D rad) ω s st_in E)
    (hcl : ∀ s, D.clear s = clearLoc P H PrivCoord PrivVal B0 C s)
    (hcuts : ∀ ω s hc pre hb, clrCuts pre
      (nodeOf s (midPair D P.u P.v ω s (runPair D P.u P.v ω s.val)).1) B0 ⊆ (D3 ω s hc pre hb).cuts)
    (hV : ∀ ω s hc pre hb, (D3 ω s hc pre hb).V = clrV pre
      (nodeOf s (midPair D P.u P.v ω s (runPair D P.u P.v ω s.val)).1) B0 C (D3 ω s hc pre hb).cuts)
    (hF : ∀ ω s hc pre hb, (D3 ω s hc pre hb).F = clrF pre
      (nodeOf s (midPair D P.u P.v ω s (runPair D P.u P.v ω s.val)).1) B0 C (D3 ω s hc pre hb).cuts)
    (b : Fin H.m → ℝ) (hb : ∀ ω s hc pre hb, (D3 ω s hc pre hb).b = b s)
    (hrs : ∀ ω s hc pre hb, ∀ E ∈ Ioo P.u P.v, ∀ i, (D3 ω s hc pre hb).rs E i =
      mid2Val D P.u P.v ω s (runPair D P.u P.v ω s.val) E i) :
    RunFollows (runCommitDataOfF X.toSweepProbData X.toFamSweep
      (commitStep3 hNum h4 hRo D3) hNx S0 hbuf0 ht) D rad b B0 C where
  clear := hcl
  sweep := sweep_follows _ _ S0 hbuf0 ht D rad hX
  cuts ω s hc := hcuts ω s hc _ (runSweepOut_bufMidF _ _ _ S0 hbuf0 ht ω s.val s.isLt)
  V ω s hc := hV ω s hc _ (runSweepOut_bufMidF _ _ _ S0 hbuf0 ht ω s.val s.isLt)
  F ω s hc := hF ω s hc _ (runSweepOut_bufMidF _ _ _ S0 hbuf0 ht ω s.val s.isLt)
  z ω s hc E _ _ i := by
    rw [← hb ω s hc _ (runSweepOut_bufMidF _ _ _ S0 hbuf0 ht ω s.val s.isLt)]
    rfl
  rs ω s hc E hE _ i :=
    hrs ω s hc _ (runSweepOut_bufMidF _ _ _ S0 hbuf0 ht ω s.val s.isLt) E hE i.1

end Commit

section ExecB2

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
  {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}
  {KS : SweepConsts} {D : RunLoc sch} {rad : Fin H.m → ℝ}
  {Ic : Buf0.Incl P} {π : Buf0.Par} {C_ord c_o C₁ : ℝ} {Qx Qmx : FamPred H PrivCoord PrivVal}
  (hO : ∀ ω s, SchedOK (storedExec D rad) ω s)
  (hDc : ∀ ω (s : Fin H.m) st_in prevCuts, bufC Ic π C_ord c_o (ExtraQ π Qx) s ω st_in prevCuts →
    DataConst (storedExec D rad) ω s st_in prevCuts)
  (hmap : StageMap Ic π C_ord c_o C₁ Qx Qmx (storedExec D rad)) (hC₁ : 0 < C₁)
  (hclk : H.clock 0 ≤ sharpClock P.q C₁)
  (hx : ∀ s : Fin H.m, ¬ s.val + 1 ≤ H.J_clear → ∀ ω st cuts, Qmx (s.val + 1) ω st cuts →
    Qx (s.val + 1) ω st cuts)
  (cellBound : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → ℕ)
  (G : SweepDagData P H P_priv privSite KS)

/-- The hypothesis `hX` for `execB2 (storedExec D rad)`. -/
theorem execB2_nextState (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ) (hleg) (hb) (E : ℝ) :
    (GapA.sweepTransitionB2 (execB2 (storedExec D rad) hO hDc hmap hC₁ hclk hx cellBound G)
      ω s st_in prevCuts hleg hb).nextState E = execNextM (storedExec D rad) ω s st_in E := rfl

end ExecB2

end

end Anderson3D.GapA.Sched
