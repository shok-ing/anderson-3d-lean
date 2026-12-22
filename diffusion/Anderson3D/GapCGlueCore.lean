import Anderson3D.GapCGlueRule
import Anderson3D.MasterRepair3Concrete

/-!
# Part C glue: `CommitCoreData` with the discrete part built

* `ResetPart` : the analytic part of `CommitCoreData` (stored reset values and reset core) for given
  installed set, failed set and cuts;
* `coreDataOf` : `CommitCoreData` for one sweep output, with `V = clrV`, `F = clrF` and the cuts
  `clrCuts ∪ extra`; the inputs are `RecConst`, the clock condition and a `ResetPart`;
* `recConst_of_famNode` : `RecConst` from the node clauses `FamNode` of the mid-stage buffer;
* `recConst_dagNode` : the same for the node cuts of the replay graph;
* `commitFamily3Of` : the family asked by the assembly;
* `runClearingRule_commitFamily3Of` : `RunClearingRule` for its run commit data.
-/

namespace Anderson3D.GapCGlue

open Set
open Anderson3D
open Anderson3D.StageState
open Anderson3D.StageTrans
open Anderson3D.HeatExec
open Anderson3D.Multiscale
open Anderson3D.Multiscale.MasterRepair3
open Anderson3D.GapB
open Anderson3D.GapBIn
open Anderson3D.GapCLegal
open Anderson3D.GapALegal
open Anderson3D.FullAssemblyRepaired3
open Anderson3D.GapAReset2
open AndersonTools
open AndersonTools.Freedman

noncomputable section

set_option linter.unusedSectionVars false

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]

/-- **Analytic part of the commit data** for given installed set, failed set and cuts: the stored
values of the second reset, and the reset core. The fields are those of `CommitCoreData`. -/
structure ResetPart (I : Buf0.Incl P) (π : Buf0.Par) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : ℕ)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s) (V F : ℝ → Finset (Torus3D H.L))
    (cuts : Finset ℝ) (ε : ℝ) where
  rs : ℝ → Torus3D H.L → ℂ
  b : ℝ
  rs_const : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v, Replay.sameCell cuts E₁ E₂ →
    rs E₁ = rs E₂
  core : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) →
    ∃ (C : PreCommitCore (bufP (Buf0.Bf P H I π) (Buf0.Bf_ord P H I π) (s + 1))
        (bufH H (Buf0.Bf_ord P H I π) (s + 1)) (fullOmegaTrueSign ω) s (pre.nextState E) (V E) (F E)
        ((Buf0.BfMid P H I π).c_r (s + 1)) ((Buf0.BfMid P H I π).C_r (s + 1))
        ((Buf0.BfMid P H I π).c_A (s + 1)) ((Buf0.BfMid P H I π).C_A (s + 1)))
      (R_F C_inv : ℝ),
      SecondResetInputs C R_F b C_inv ((Buf0.BfMid P H I π).c_κ (s + 1))
        ((Buf0.BfMid P H I π).C_κ (s + 1)) ∧
      C.θ₂ ≤ ε ∧
      (2 * (Buf0.Bf P H I π).M_aux (s + 1) +
        2 * (pre.nextState E).t * (Buf0.BfMid P H I π).C_r (s + 1) +
        (pre.nextState E).t * C.θ₂) * C.θ₂ ≤ ε ∧
      (1 - (5 + 12 * ((Buf0.BfMid P H I π).C_r (s + 1) / (Buf0.BfMid P H I π).c_r (s + 1)) ^ 2) *
        (C.θ₂ / (Buf0.BfMid P H I π).c_r (s + 1)))⁻¹ * C.C_sharp_comm ≤ csLevel P π (s + 1)
  rs_near : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) →
    ∀ i : {x // x ∈ (cst P.σ (fullOmegaTrueSign ω) (pre.nextState E) (V E) (F E)).activeSet},
    ‖rs E i.1 - (((cst P.σ (fullOmegaTrueSign ω) (pre.nextState E) (V E) (F E)).site i.1).rExact +
      secondResetZ (P := P) (H := H) b (fullOmegaTrueSign ω) (pre.nextState E) (V E) (F E) i)‖ ≤
        (pre.nextState E).t ^ (5000 : ℕ)

/-- **`CommitCoreData` for one sweep output**, the discrete part being built from the heat decisions. -/
def coreDataOf {I : Buf0.Incl P} {π : Buf0.Par} {ω : FullOmega H.L H.m PrivCoord PrivVal}
    {s : Fin H.m} (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (node : Torus3D H.L → Finset ℝ) (B0 : ℕ) (C : ℝ) (extra : Finset ℝ) {ε : ℝ}
    (hok : HeatEntryClockOK P (H.clock (s.val + 1))) (hrc : RecConst pre node)
    (A : ResetPart I π ω s.val pre (clrV pre node B0 C (clrCuts pre node B0 ∪ extra))
      (clrF pre node B0 C (clrCuts pre node B0 ∪ extra)) (clrCuts pre node B0 ∪ extra) ε) :
    CommitCoreData I π ω s.val pre (fun _ => True) ε where
  V := clrV pre node B0 C (clrCuts pre node B0 ∪ extra)
  F := clrF pre node B0 C (clrCuts pre node B0 ∪ extra)
  rs := A.rs
  b := A.b
  cuts := clrCuts pre node B0 ∪ extra
  cellBound := (clrCuts pre node B0 ∪ extra).card + 1
  cuts_sup := stageCuts_sub_clrCuts.trans Finset.subset_union_left
  V_const := fun _ _ _ _ h => clrV_const h
  F_const := fun _ _ _ _ h => clrF_const h
  rs_const := A.rs_const
  rule := fun E hE hc => clrRule hok hE hrc Finset.subset_union_left (by exact_mod_cast hc)
    fun B hB _ => ⟨compAnchor B, compAnchor_mem (comp_nonempty (Finset.mem_filter.mp hB).1),
      compAnchor B, by
        rw [ResetGeom.torusL1Dist_self, Nat.cast_zero]
        obtain ⟨hst, hleg⟩ := pre.legal_next E hE fun h => hc (by
          exact_mod_cast Finset.mem_union_left _ (stageCuts_sub_clrCuts h))
        rw [hleg.t_eq]; exact Real.rpow_nonneg (H.clock_pos _).le _, trivial⟩
  core := A.core
  rs_near := A.rs_near

/-- `RecConst` from the node clauses, if the node cuts at `y` contain those of the sites near `y`. -/
theorem recConst_of_famNode {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m}
    {pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val} {node : Torus3D H.L → Finset ℝ}
    {c : ℕ → FullOmega H.L H.m PrivCoord PrivVal → Torus3D H.L → Finset ℝ}
    (h : FamNode c (s.val + 1) ω pre.nextState pre.stageCuts)
    (hc : ∀ y, ∀ x ∈ recBall H s y, c (s.val + 1) ω x ⊆ node y) : RecConst pre node :=
  fun y lo hi hcell E hE _ E' hE' _ x hx => by
    obtain ⟨h1, h2, h3, _, _, h6⟩ := h.site_const x E (hcell.sub hE) E' (hcell.sub hE')
      (GapC.sameCell_mono (hc y x hx) (sameCell_of_isCell hcell hE hE'))
    exact ⟨h1, h3, h6, h2⟩

/-- Node cuts at the predecessors of the clearing anchor `y`, for a cut family `N` of the replay graph
(`GapBIn.swNode` is this for the cut family of a sweep contract). -/
def dagNode (N : FullOmega H.L H.m PrivCoord PrivVal → ReplayNode H.L P.Nc H.m → Finset ℝ)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (y : Torus3D H.L) : Finset ℝ :=
  ((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds (.clearingAnchor s y)).biUnion (N ω)

/-- `RecConst` for the cuts of the replay graph, if the mid-stage buffer has the node clauses for the
cuts of the preliminary resets. -/
theorem recConst_dagNode {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m}
    {pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val}
    {N : FullOmega H.L H.m PrivCoord PrivVal → ReplayNode H.L P.Nc H.m → Finset ℝ}
    (h : FamNode (nodeCutsMid N) (s.val + 1) ω pre.nextState pre.stageCuts) :
    RecConst pre (dagNode N ω s) :=
  recConst_of_famNode h fun y x hx c hc => by
    have hc' : c ∈ N ω (.prelimReset s x) := by
      simpa only [nodeCutsMid, s.isLt, dite_true, Fin.eta] using hc
    refine Finset.mem_biUnion.mpr ⟨.prelimReset s x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hc'⟩
    · simp only [ReplayNode.layer]
    · change ResetGeom.torusL1Dist H.L y x ≤ Nat.ceil (H.clock (s.val + 1) ^ (-10 : ℝ))
      exact Nat.cast_le.mp ((Finset.mem_filter.mp hx).2.trans (Nat.le_ceil _))

/-- **The commit family of the assembly.** -/
def commitFamily3Of {I : Buf0.Incl P} {π : Buf0.Par} {C_ord c_o : ℝ}
    {Qm : FamPred H PrivCoord PrivVal} {ε : ℕ → ℝ}
    (node : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ) (B0 : ℕ) (C : ℝ)
    (extra : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
      StageTransitionOutput P H (fullOmegaTrueSign ω) s.val → Finset ℝ)
    (hok : ∀ s : Fin H.m, s.val + 1 ≤ H.J_clear → HeatEntryClockOK P (H.clock (s.val + 1)))
    (hrc : ∀ ω (s : Fin H.m), s.val + 1 ≤ H.J_clear →
      ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
      bufMidC I π C_ord c_o Qm (s.val + 1) ω pre.nextState pre.stageCuts → RecConst pre (node ω s))
    (A : ∀ ω (s : Fin H.m), s.val + 1 ≤ H.J_clear →
      ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
      bufMidC I π C_ord c_o Qm (s.val + 1) ω pre.nextState pre.stageCuts →
      ResetPart I π ω s.val pre (clrV pre (node ω s) B0 C (clrCuts pre (node ω s) B0 ∪ extra ω s pre))
        (clrF pre (node ω s) B0 C (clrCuts pre (node ω s) B0 ∪ extra ω s pre))
        (clrCuts pre (node ω s) B0 ∪ extra ω s pre) (ε s.val)) :
    CommitFamily3 I π C_ord c_o Qm ε := fun ω s hcl pre hb =>
  coreDataOf pre (node ω s) B0 C (extra ω s pre) (hok s hcl) (hrc ω s hcl pre hb) (A ω s hcl pre hb)

section Run

variable {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
  {Buf : FamPred H PrivCoord PrivVal}
  {I : Buf0.Incl P} {π : Buf0.Par} {C_ord c_o : ℝ} {Qm : FamPred H PrivCoord PrivVal} {ε : ℕ → ℝ}
  (SP : MasterRepair2.SweepProbData P H PrivCoord PrivVal P_priv privSite)
  (SW : FamSweep P H PrivCoord PrivVal Buf (bufMidC I π C_ord c_o Qm))
  {node : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ} {B0 : ℕ} {C : ℝ}
  {extra : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
      StageTransitionOutput P H (fullOmegaTrueSign ω) s.val → Finset ℝ}
  (hok : ∀ s : Fin H.m, s.val + 1 ≤ H.J_clear → HeatEntryClockOK P (H.clock (s.val + 1)))
  (hrc : ∀ ω (s : Fin H.m), s.val + 1 ≤ H.J_clear →
    ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
    bufMidC I π C_ord c_o Qm (s.val + 1) ω pre.nextState pre.stageCuts → RecConst pre (node ω s))
  (A : ∀ ω (s : Fin H.m), s.val + 1 ≤ H.J_clear →
    ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
    bufMidC I π C_ord c_o Qm (s.val + 1) ω pre.nextState pre.stageCuts →
    ResetPart I π ω s.val pre (clrV pre (node ω s) B0 C (clrCuts pre (node ω s) B0 ∪ extra ω s pre))
      (clrF pre (node ω s) B0 C (clrCuts pre (node ω s) B0 ∪ extra ω s pre))
      (clrCuts pre (node ω s) B0 ∪ extra ω s pre) (ε s.val))
  (hNum : InstallNumerics P H (stdScales H C_ord c_o)) (h4 : H.clock 0 ≤ 1 / 4)
  (hR : ∀ s, Buf0.AllRooms P H I π s (ε s))
  (hD : ∀ ω s hclear pre hb,
    Buf (s.val + 1) ω (GapC.commitOfData pre
        (commitStep3 hNum h4 hR (commitFamily3Of node B0 C extra hok hrc A) ω s hclear pre hb)).nextState
      (GapC.commitOfData pre
        (commitStep3 hNum h4 hR (commitFamily3Of node B0 C extra hok hrc A) ω s hclear pre hb)).stageCuts)
  (S0 : Stage0StartData P H)
  (hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal, Buf 0 ω (initStageState P H S0) S0.initCuts)
  (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite
    (swOfF SP SW (FamCommit.ofData Buf _
      (commitStep3 hNum h4 hR (commitFamily3Of node B0 C extra hok hrc A)) hD) S0 hbuf0))

/-- **The installation rule on the assembled run**, for the commit family `commitFamily3Of`. -/
def runClearingRule_commitFamily3Of
    (hrep : PostSweepReplay P H PrivCoord PrivVal privSite
      (runPre S0 (inputsOfF SP SW (FamCommit.ofData Buf _
        (commitStep3 hNum h4 hR (commitFamily3Of node B0 C extra hok hrc A)) hD) S0 hbuf0 ht)) node)
    (hC : 0 ≤ C) (hlam : H.lam ≤ (heatConstsOf P B0).lamStar)
    (hsmall : H.clock 0 ≤ (heatConstsOf P B0).tStar) (hBR : BPar ≤ B0) (hCχ : 10 ≤ SP.C_chi)
    (hnum : OtherFails (runPre S0 (inputsOfF SP SW (FamCommit.ofData Buf _
        (commitStep3 hNum h4 hR (commitFamily3Of node B0 C extra hok hrc A)) hD) S0 hbuf0 ht)) node B0 C
      ht.heatNumFail) :
    GapC.RunClearingRule (runCommitDataOfF SP SW
      (commitStep3 hNum h4 hR (commitFamily3Of node B0 C extra hok hrc A)) hD S0 hbuf0 ht) :=
  runClearingRule_of_dec _ (node := node) (B0 := B0) (C := C) hrep hok hC hlam hsmall hBR hCχ h4 hnum
    (fun _ _ _ _ => Finset.subset_union_left) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl

end Run

end

end Anderson3D.GapCGlue
