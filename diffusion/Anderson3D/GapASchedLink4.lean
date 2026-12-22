import Anderson3D.GapASchedLink3
import Anderson3D.GapCCoreFamily
import Anderson3D.GapAExec2Loc

/-!
# Part A, link 4: the stored vector of the second reset in the commit family

* `mid2Val_const`: the stored vector of the second reset is constant on the cells of every cut set
  which contains the node cuts at the end of the stage.
* `assembled_follows`, `assembled_state_eq`: the link for the run assembled from the concrete schedule,
  its stored run `schedRunLoc`, the heat clearing step and `commitFamily`.
* `storedReset_run`: `GapCCore.StoredReset` with this vector.
* `commitFamily_fields`: the fields of `GapCCore.commitFamily` used by `runFollows_of_commit`.
-/

namespace Anderson3D.GapA.Sched

open Set
open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.Multiscale Anderson3D.SweepReset
open Anderson3D.GapA.Exec Anderson3D.GapLoc Anderson3D.GapBIn Anderson3D.GapCGlue
open Anderson3D.GapCCore Anderson3D.GapCLegal Anderson3D.GapALegal Anderson3D.GapAReset2
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Multiscale.MasterRepair3
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} {PrivVal : PrivCoord → Type}
  {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val} {D : RunLoc sch}

/-- Node cuts of all sites at the boundary after stage `s`. -/
def endCuts (D : RunLoc sch) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) : Finset ℝ :=
  Finset.univ.biUnion (runPair D P.u P.v ω (s.val + 1)).1

lemma stagePair_clear (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (hc : s.val + 1 ≤ H.J_clear)
    (p : Pr H) : stagePair D P.u P.v ω s p =
      stepPair ((D.reset2 s).layer _ id) P.u P.v ω (clearPair D P.u P.v ω s p) := ite_eq_left hc

/-- **The stored vector of the second reset is constant on cells.** -/
theorem mid2Val_const (hD : RunLocOK D P.u P.v) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (hc : s.val + 1 ≤ H.J_clear) {U : Finset ℝ} (hU : endCuts D ω s ⊆ U) {E₁ E₂ : ℝ}
    (h : Replay.sameCell U E₁ E₂) :
    mid2Val D P.u P.v ω s (runPair D P.u P.v ω s.val) E₁ =
      mid2Val D P.u P.v ω s (runPair D P.u P.v ω s.val) E₂ := by
  funext x
  refine ancDec_const ((hD.reset2 s).reads _ id) (clearPair_const ω hD s (runPair_const ω hD s.val))
    (sameCell_sub (fun c hx => ?_) h)
  refine hU (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩)
  rw [runPair_succ, stagePair_clear ω s hc]
  exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_singleton_self x, hx⟩

variable [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)]

/-- **`StoredReset` of the commit family from the stored run**, for cuts containing the node cuts at the
end of the stage.  Input: the stored vector is within `t ^ 5000` of the exact second reset. -/
def storedReset_run (hD : RunLocOK D P.u P.v) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (hc : s.val + 1 ≤ H.J_clear) (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (V F : ℝ → Finset (Torus3D H.L)) {U : Finset ℝ} (hU : endCuts D ω s ⊆ U) (b : ℝ)
    (hnear : ∀ E ∈ Ioo P.u P.v, E ∉ (U : Set ℝ) →
      ∀ i : {x // x ∈ (cst P.σ (fullOmegaTrueSign ω) (pre.nextState E) (V E) (F E)).activeSet},
      ‖mid2Val D P.u P.v ω s (runPair D P.u P.v ω s.val) E i.1 -
        (((cst P.σ (fullOmegaTrueSign ω) (pre.nextState E) (V E) (F E)).site i.1).rExact +
          secondResetZ (P := P) (H := H) b (fullOmegaTrueSign ω) (pre.nextState E) (V E) (F E) i)‖ ≤
        (pre.nextState E).t ^ (5000 : ℕ)) :
    StoredReset ω s.val pre V F U b where
  rs := mid2Val D P.u P.v ω s (runPair D P.u P.v ω s.val)
  rs_const := fun _ _ _ _ h => mid2Val_const hD ω s hc hU h
  rs_near := hnear

/-- **The fields of the commit family of the assembly** which enter `runFollows_of_commit`. -/
theorem commitFamily_fields {P₀ : ScaleParams} {Ic : Buf0.Incl P} {π : Buf0.Par}
    {C C₁ K Cθ t₀ C_ord c_o : ℝ} (hK : CoreConsts P₀ (cOut P C) C₁ K Cθ t₀)
    (N : CoreNum P₀ C C₁ K Cθ t₀ H Ic π C_ord c_o) (hC : 0 ≤ C) {Qmx : FamPred H PrivCoord PrivVal}
    (node : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ) (B0 : ℕ)
    (more : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
      StageTransitionOutput P H (fullOmegaTrueSign ω) s.val → Finset ℝ) (hrc) (S)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (hc : s.val + 1 ≤ H.J_clear)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (hb : bufMidC Ic π C_ord c_o (ExtraQm π C₁ Qmx) (s.val + 1) ω pre.nextState pre.stageCuts) :
    let Z := commitFamily hK N hC (Qmx := Qmx) node B0 more hrc S ω s hc pre hb
    clrCuts pre (node ω s) B0 ⊆ Z.cuts ∧ Z.V = clrV pre (node ω s) B0 C Z.cuts ∧
      Z.F = clrF pre (node ω s) B0 C Z.cuts ∧ Z.b = coreRad H K s.val ∧
      Z.rs = (S ω s hc pre hb).rs ∧ more ω s pre ⊆ Z.cuts :=
  ⟨Finset.subset_union_left, rfl, rfl, rfl, rfl,
    Finset.subset_union_right.trans Finset.subset_union_right⟩

/-! ## The assembled run of the concrete schedule -/

section Assembled

variable {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
  {I : SchedInp P H} (F : SeedFam P_priv I privSite) (A_pass : ℝ) (B0 : ℕ) (T : StoredData I)
  (S0 : Stage0StartData P H) {KS : SweepConsts} {rad : Fin H.m → ℝ}
  {P₀ : ScaleParams} {Ic : Buf0.Incl P} {π : Buf0.Par} {C C₁ K Cθ t₀ C_ord c_o : ℝ}
  (hK : CoreConsts P₀ (cOut P C) C₁ K Cθ t₀) (N : CoreNum P₀ C C₁ K Cθ t₀ H Ic π C_ord c_o)
  (hC : 0 ≤ C) {Buf Qmx : FamPred H PrivCoord PrivVal}
  (X : GapA.SweepExecutionB2 P H PrivCoord PrivVal P_priv privSite KS Buf
    (bufMidC Ic π C_ord c_o (ExtraQm π C₁ Qmx)))
  (more : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val → Finset ℝ)

/-- Node cuts of the clearing anchors in the stored run of the concrete schedule. -/
abbrev schedNode (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) : Torus3D H.L → Finset ℝ :=
  nodeOf s (midPair (schedRunLoc F A_pass B0 C T S0) P.u P.v ω s
    (runPair (schedRunLoc F A_pass B0 C T S0) P.u P.v ω s.val)).1

variable
  (hrc : ∀ ω (s : Fin H.m), s.val + 1 ≤ H.J_clear →
    ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
    bufMidC Ic π C_ord c_o (ExtraQm π C₁ Qmx) (s.val + 1) ω pre.nextState pre.stageCuts →
    RecConst pre (schedNode (C := C) F A_pass B0 T S0 ω s))
  (S : ∀ ω (s : Fin H.m), s.val + 1 ≤ H.J_clear →
    ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
    bufMidC Ic π C_ord c_o (ExtraQm π C₁ Qmx) (s.val + 1) ω pre.nextState pre.stageCuts →
    let nd := schedNode (C := C) F A_pass B0 T S0
    StoredReset ω s.val pre
      (clrV pre (nd ω s) B0 C (clrCuts pre (nd ω s) B0 ∪ extraCuts nd B0 C more ω s pre))
      (clrF pre (nd ω s) B0 C (clrCuts pre (nd ω s) B0 ∪ extraCuts nd B0 C more ω s pre))
      (clrCuts pre (nd ω s) B0 ∪ extraCuts nd B0 C more ω s pre) (coreRad H K s.val))
  (hNx : ∀ ω s hclear pre hb, Buf (s.val + 1) ω
    (GapC.commitOfData pre (commitStep3 N.num N.h4 N.rooms
      (commitFamily hK N hC _ B0 more hrc S) ω s hclear pre hb)).nextState
    (GapC.commitOfData pre (commitStep3 N.num N.h4 N.rooms
      (commitFamily hK N hC _ B0 more hrc S) ω s hclear pre hb)).stageCuts)
  (hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal, Buf 0 ω (initStageState P H S0) S0.initCuts)
  (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite
    (swOfF X.toSweepProbData X.toFamSweep
      (FamCommit.ofData _ _ (commitStep3 N.num N.h4 N.rooms (commitFamily hK N hC _ B0 more hrc S)) hNx)
      S0 hbuf0))

/-- **The assembled run follows the stored run**: the schedule `sched`, the heat clearing step and the
commit family `GapCCore.commitFamily` at the node cuts of the stored run. -/
theorem assembled_follows
    (hX : ∀ ω s st_in prevCuts hleg hb E, (GapA.sweepTransitionB2 X ω s st_in prevCuts hleg hb).nextState E =
      execNextM (storedExec (schedRunLoc F A_pass B0 C T S0) rad) ω s st_in E)
    (hrs : ∀ ω s hc pre hb, (S ω s hc pre hb).rs = mid2Val (schedRunLoc F A_pass B0 C T S0) P.u P.v ω s
      (runPair (schedRunLoc F A_pass B0 C T S0) P.u P.v ω s.val)) :
    RunFollows (runCommitDataOfF X.toSweepProbData X.toFamSweep
      (commitStep3 N.num N.h4 N.rooms (commitFamily hK N hC _ B0 more hrc S)) hNx S0 hbuf0 ht)
      (schedRunLoc F A_pass B0 C T S0) rad (fun s => coreRad H K s.val) B0 C :=
  runFollows_of_commit X N.num N.h4 N.rooms _ hNx S0 hbuf0 ht hX (fun _ => rfl)
    (fun _ _ _ _ _ => Finset.subset_union_left) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) _
    (fun _ _ _ _ _ => rfl) fun ω s hc pre hb _ _ i => congrFun (congrFun (hrs ω s hc pre hb) _) i

/-- **The link.**  Off its final cuts, the assembled run at stage `k` is the exact run `exState` of the
stored decisions, and the energy is off the clearing cuts of the stored run. -/
theorem assembled_state_eq (hT : StoredDataOK T)
    (hX : ∀ ω s st_in prevCuts hleg hb E, (GapA.sweepTransitionB2 X ω s st_in prevCuts hleg hb).nextState E =
      execNextM (storedExec (schedRunLoc F A_pass B0 C T S0) rad) ω s st_in E)
    (hrs : ∀ ω s hc pre hb, (S ω s hc pre hb).rs = mid2Val (schedRunLoc F A_pass B0 C T S0) P.u P.v ω s
      (runPair (schedRunLoc F A_pass B0 C T S0) P.u P.v ω s.val))
    (hreg : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal,
      FamRegular 0 ω (initStageState P H S0) S0.initCuts)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (k : ℕ) (hk : k ≤ H.m) {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hn : E ∉ GapC.repairedFinalCuts P H S0 (inputsOfF X.toSweepProbData X.toFamSweep _ S0 hbuf0 ht) ω) :
    (GapC.repairedRun P H S0 (inputsOfF X.toSweepProbData X.toFamSweep _ S0 hbuf0 ht) ω k hk).state E =
        exState (schedRunLoc F A_pass B0 C T S0) P.u P.v (resetRoot rad)
          (resetRoot fun s => coreRad H K s.val) (initStageState P H S0 E) E ω k ∧
      ClearGood (schedRunLoc F A_pass B0 C T S0) P.u P.v E k ω :=
  repairedRun_state_eq_final (schedRunLocOK F A_pass B0 C hT S0)
    (assembled_follows F A_pass B0 T S0 hK N hC X more hrc S hNx hbuf0 ht hX hrs)
    (fun E hE hn => (recQ_start F A_pass B0 C T S0 (hreg ω)).1 E hE hn) ω k hk hE hn

end Assembled

end

end Anderson3D.GapA.Sched
