import Anderson3D.GapBIn19
import Anderson3D.GapCCoreFamily

/-!
# Part B inputs, section 21: the installation rule for the commit family of the assembly

`bandCore` : `coreOfConcrete` with `GapCCore.commitFamily`.
`bandCore_cuts`, `bandCore_V`, `bandCore_F` : on its run, for every heat contract, the commit contains
the cuts `clrCuts`, installs `clrV` and fails `clrF`.
`bandHeatInputs`, `bandHeatContract`, `bandClearingRule` : trial inputs, heat contract, installation rule.
-/

namespace Anderson3D.GapBIn

open Set
open Anderson3D
open Anderson3D.StageState
open Anderson3D.HeatExec
open Anderson3D.Stage0Discharge
open Anderson3D.Multiscale
open Anderson3D.Multiscale.MasterRepair3
open Anderson3D.GapB
open Anderson3D.GapCGlue
open Anderson3D.GapCCore
open Anderson3D.GapA.Exec
open Anderson3D.FullAssemblyRepaired
open Anderson3D.FullAssemblyRepaired3
open AndersonTools

noncomputable section

variable {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q)
  (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc) (σ_exec σ : ℝ) (hσ0 : 0 < σ)
  (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))

/-- Profile of the commit core. -/
abbrev coreProfile : Buf0.Par := profile3 q hq_lo hq_lt1 (half_pos Freedman.sPar_pos)

variable (H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt))
  (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b)))
  {P₀ : ScaleParams} {C C₁ K₂ Cθ t₀ C_ord c_o Kc : ℝ}
  (hK : CoreConsts P₀ (cOut (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) C) C₁ K₂ Cθ t₀)
  (N : CoreNum P₀ C C₁ K₂ Cθ t₀ H (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
    (coreProfile q hq_lo hq_lt1) C_ord c_o)
  (h5 : 1 / 5 ≤ C) (hKc : 0 ≤ Kc)
  (hS : Buf0.CoreSmall (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
    (coreProfile q hq_lo hq_lt1) Kc)
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (privSite : PrivCoord → Torus3D H.L)
  (K : GapA.SweepConsts) {Q Qmx : FamPred H PrivCoord PrivVal}
  (X : GapA.SweepExecutionB2 _ H PrivCoord PrivVal P_priv privSite K
    (bufC (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
      (coreProfile q hq_lo hq_lt1) C_ord c_o Q)
    (bufMidC (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
      (coreProfile q hq_lo hq_lt1) C_ord c_o (ExtraQm (coreProfile q hq_lo hq_lt1) C₁ Qmx)))
  (hQ0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal,
    Q 0 ω (initStageState _ H (bandS0 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0))
      (bandS0 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0).initCuts)
  (node : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ) (B0 : ℕ)
  (more : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
    StageTransitionOutput _ H (fullOmegaTrueSign ω) s.val → Finset ℝ)
  (hrc : ∀ ω (s : Fin H.m), s.val + 1 ≤ H.J_clear →
    ∀ pre : StageTransitionOutput _ H (fullOmegaTrueSign ω) s.val,
    bufMidC (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) (coreProfile q hq_lo hq_lt1)
      C_ord c_o (ExtraQm (coreProfile q hq_lo hq_lt1) C₁ Qmx) (s.val + 1) ω pre.nextState
      pre.stageCuts → RecConst pre (node ω s))
  (S : ∀ ω (s : Fin H.m), s.val + 1 ≤ H.J_clear →
    ∀ pre : StageTransitionOutput _ H (fullOmegaTrueSign ω) s.val,
    bufMidC (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) (coreProfile q hq_lo hq_lt1)
      C_ord c_o (ExtraQm (coreProfile q hq_lo hq_lt1) C₁ Qmx) (s.val + 1) ω pre.nextState
      pre.stageCuts →
    StoredReset ω s.val pre
      (clrV pre (node ω s) B0 C (clrCuts pre (node ω s) B0 ∪ extraCuts node B0 C more ω s pre))
      (clrF pre (node ω s) B0 C (clrCuts pre (node ω s) B0 ∪ extraCuts node B0 C more ω s pre))
      (clrCuts pre (node ω s) B0 ∪ extraCuts node B0 C more ω s pre) (coreRad H K₂ s.val))

/-- The commit family of the assembly for the band. -/
abbrev bandCommit :=
  commitFamily hK N (le_trans (by norm_num) h5 : (0 : ℝ) ≤ C) node B0 more hrc S

variable
  (hQc : ∀ ω s hclear pre hb', Q (s.val + 1) ω
    (GapC.commitOfData pre (commitStep3 N.num N.h4 N.rooms
      (bandCommit ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H hK N h5 node B0 more hrc S)
      ω s hclear pre hb')).nextState
    (GapC.commitOfData pre (commitStep3 N.num N.h4 N.rooms
      (bandCommit ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H hK N h5 node B0 more hrc S)
      ω s hclear pre hb')).stageCuts)

/-- **The core with the commit family of the assembly.** -/
abbrev bandCore :=
  coreOfConcrete ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0 (half_pos Freedman.sPar_pos)
    hKc N.num N.h4 N.rooms hS P_priv privSite K Q _ X hQ0
    (bandCommit ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H hK N h5 node B0 more hrc S) hQc

section Facts

variable (ht : HeatProcessExecContract _ H PrivCoord PrivVal P_priv privSite (bandCore ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0 hK N h5 hKc hS P_priv privSite K X
      hQ0 node B0 more hrc S hQc).sw)
  (ω : FullOmega H.L H.m PrivCoord PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) (hcl : k + 1 ≤ H.J_clear)

/-- The commit contains the cuts of the decisions. -/
theorem bandCore_cuts :
    clrCuts (runPre (bandS0 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0) ((bandCore ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0 hK N h5 hKc hS P_priv privSite K X
      hQ0 node B0 more hrc S hQc).inputs ht) ω ⟨k, Nat.lt_of_succ_le hk⟩) (node ω ⟨k, Nat.lt_of_succ_le hk⟩) B0 ⊆
      (((bandCore ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0 hK N h5 hKc hS P_priv privSite K X
      hQ0 node B0 more hrc S hQc).R ht).D ω k hk hcl).stageCuts := Finset.subset_union_left

/-- The commit installs `clrV`. -/
theorem bandCore_V :
    (((bandCore ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0 hK N h5 hKc hS P_priv privSite K X
      hQ0 node B0 more hrc S hQc).R ht).D ω k hk hcl).V_del =
      clrV (runPre (bandS0 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0) ((bandCore ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0 hK N h5 hKc hS P_priv privSite K X
      hQ0 node B0 more hrc S hQc).inputs ht) ω ⟨k, Nat.lt_of_succ_le hk⟩) (node ω ⟨k, Nat.lt_of_succ_le hk⟩) B0 C
        (((bandCore ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0 hK N h5 hKc hS P_priv privSite K X
      hQ0 node B0 more hrc S hQc).R ht).D ω k hk hcl).stageCuts := rfl

/-- The commit fails `clrF`. -/
theorem bandCore_F :
    (((bandCore ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0 hK N h5 hKc hS P_priv privSite K X
      hQ0 node B0 more hrc S hQc).R ht).D ω k hk hcl).failPending =
      clrF (runPre (bandS0 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0) ((bandCore ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0 hK N h5 hKc hS P_priv privSite K X
      hQ0 node B0 more hrc S hQc).inputs ht) ω ⟨k, Nat.lt_of_succ_le hk⟩) (node ω ⟨k, Nat.lt_of_succ_le hk⟩) B0 C
        (((bandCore ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0 hK N h5 hKc hS P_priv privSite K X
      hQ0 node B0 more hrc S hQc).R ht).D ω k hk hcl).stageCuts := rfl

end Facts

variable (hrep : PostSweepReplay _ H PrivCoord PrivVal privSite (corePre (bandCore ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0 hK N h5 hKc hS P_priv privSite K X
      hQ0 node B0 more hrc S hQc)) node)
  (hnode : ∀ ω (s : Fin H.m), s.val + 1 ≤ H.J_clear → ∀ y,
    node ω s y ⊆ dagNode X.toSweepProbData.dagCuts ω s y)
  (hs : HeatRunSmall _ H B0) {C_heat : ℝ} (hC : K.C_heat_cut ≤ C_heat)

/-- The trial inputs of the band core. -/
abbrev bandHeatInputs := coreHeatInputs (bandCore ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0 hK N h5 hKc hS P_priv privSite K X
      hQ0 node B0 more hrc S hQc) hrep hnode hs

/-- The heat contract of the band core. -/
abbrev bandHeatContract := coreHeatContract (bandCore ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0 hK N h5 hKc hS P_priv privSite K X
      hQ0 node B0 more hrc S hQc) hrep hnode hs hC

/-- **The installation rule on the run of the band core.** -/
def bandClearingRule (hBR : Freedman.BPar ≤ B0) (hχ : 10 ≤ K.C_chi) :
    GapC.RunClearingRule ((bandCore ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0 hK N h5 hKc hS P_priv privSite K X
      hQ0 node B0 more hrc S hQc).R (coreHeatContract (bandCore ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0 hK N h5 hKc hS P_priv privSite K X
      hQ0 node B0 more hrc S hQc) hrep hnode hs hC)) :=
  coreClearingRule (bandCore ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0 hK N h5 hKc hS P_priv privSite K X
      hQ0 node B0 more hrc S hQc) hrep hnode hs hC h5 hBR hχ
    (bandCore_cuts ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0 hK N h5 hKc hS P_priv
      privSite K X hQ0 node B0 more hrc S hQc _)
    (bandCore_V ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0 hK N h5 hKc hS P_priv
      privSite K X hQ0 node B0 more hrc S hQc _)
    (bandCore_F ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0 hK N h5 hKc hS P_priv
      privSite K X hQ0 node B0 more hrc S hQc _)

end

end Anderson3D.GapBIn
