import Anderson3D.FullAssemblyRepaired3
import Anderson3D.GapCLegalNextCore
import Anderson3D.GapAPrePending
import Anderson3D.MasterRepair3Stored

/-!
# The two-level core with the concrete predicates

`coreOfConcrete` fills `FullAssemblyRepaired3.StageCoreB3` at the canonical stage-0 datum with
`Buf := (FamPred.regularOf (Buf0.BufB …)).and Q`, `BufMid := (FamPred.regularOf (Buf0.BufBMid …)).and Qm`,
where `Q`, `Qm` are further family clauses (for instance `FamStored rec`, `FamNode …`):

* the first half of `hbuf0` is `Buf0.multiscale_buf0_family`;
* `commit` and the first half of `commit_buf` come from `GapCLegal.CommitCoreData`;
* the rooms, `CoreSmall` and the clock conditions come from `σ ≤ sigma3 …` (`small3`).

Left per horizon: the sweep `X`, the commit data `D`, the clauses `Q` at stage 0 and after the commit.

**The leaf predicate of `D` is `True`.**  `D` is asked for every buffered `pre`, while numerical
failure events are fixed before `pre`, and `GapC.birthLeaf` mentions the assembled inputs, hence the
commit itself.  So the rule with the real birth leaves is asked only on the run
(`StageProvenance3.rule`), after the commit has been defined.
-/

namespace Anderson3D.FullAssemblyRepaired3

open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge
open Anderson3D.Multiscale AndersonTools
open Anderson3D.FullAssemblyRepaired (bandP)
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamCommit)

noncomputable section

/-! ## 1. The commit with extra family clauses -/

section Commit

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]

/-- Concrete stage-boundary predicate with a further family clause `Q`. -/
abbrev bufC (I : Buf0.Incl P) (π : Buf0.Par) (C_ord c_o : ℝ) (Q : FamPred H PrivCoord PrivVal) :
    FamPred H PrivCoord PrivVal :=
  (FamPred.regularOf (Buf0.BufB P H I π (GapCLegal.stdScales H C_ord c_o))).and Q

/-- Concrete mid-stage predicate with a further family clause `Qm`. -/
abbrev bufMidC (I : Buf0.Incl P) (π : Buf0.Par) (C_ord c_o : ℝ) (Qm : FamPred H PrivCoord PrivVal) :
    FamPred H PrivCoord PrivVal :=
  (FamPred.regularOf (Buf0.BufBMid P H I π (GapCLegal.stdScales H C_ord c_o))).and Qm

omit [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] in
/-- `buf_noclear` from `buf_mid`, given the implication for the extra clauses. -/
theorem bufMidC_toBufC {I : Buf0.Incl P} {π : Buf0.Par} {C_ord c_o : ℝ}
    {Q Qm : FamPred H PrivCoord PrivVal} {k : ℕ} {ω : FullOmega H.L H.m PrivCoord PrivVal}
    {st : ℝ → GlobalStageState H.L} {cuts : Finset ℝ} (hQ : Qm k ω st cuts → Q k ω st cuts)
    (h : bufMidC I π C_ord c_o Qm k ω st cuts) : bufC I π C_ord c_o Q k ω st cuts :=
  ⟨FamPred.regularOf_mono (fun _ _ hx => Buf0.BufBMid.toBufB _ _ _ hx) h.1, hQ h.2⟩

/-- Commit data for every buffered sweep output, with the trivial leaf predicate. -/
abbrev CommitFamily3 (I : Buf0.Incl P) (π : Buf0.Par) (C_ord c_o : ℝ)
    (Qm : FamPred H PrivCoord PrivVal) (ε : ℕ → ℝ) : Type :=
  ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m), s.val + 1 ≤ H.J_clear →
    ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
    bufMidC I π C_ord c_o Qm (s.val + 1) ω pre.nextState pre.stageCuts →
    GapCLegal.CommitCoreData I π ω s.val pre (fun _ => True) (ε s.val)

variable {I : Buf0.Incl P} {π : Buf0.Par} {C_ord c_o : ℝ} {Qm : FamPred H PrivCoord PrivVal}
  {ε : ℕ → ℝ}

/-- The commit step data. -/
def commitStep3 (hNum : GapCLegal.InstallNumerics P H (GapCLegal.stdScales H C_ord c_o))
    (h4 : H.clock 0 ≤ 1 / 4) (hR : ∀ s, Buf0.AllRooms P H I π s (ε s))
    (D : CommitFamily3 I π C_ord c_o Qm ε)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (hclear : s.val + 1 ≤ H.J_clear)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (hb : bufMidC I π C_ord c_o Qm (s.val + 1) ω pre.nextState pre.stageCuts) :
    GapC.CommitStepData P H (fullOmegaTrueSign ω) s.val pre :=
  ((D ω s hclear pre hb).toFam h4 (hR s) fun E hE hc => (hb.1.1 E hE hc).1).toStep
    (Buf0.BfMid_ord P H I π) hNum hclear (Buf0.BfMid_nested_Bf P H I π (s.val + 1))
    fun E hE hc => (hb.1.1 E hE hc).1

omit [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] in
/-- The concrete half of `commit_buf`. -/
theorem commitStep3_buf (hNum : GapCLegal.InstallNumerics P H (GapCLegal.stdScales H C_ord c_o))
    (h4 : H.clock 0 ≤ 1 / 4) (hR : ∀ s, Buf0.AllRooms P H I π s (ε s)) {Kc : ℝ} (hKc : 0 ≤ Kc)
    (hS : Buf0.CoreSmall P π Kc) (D : CommitFamily3 I π C_ord c_o Qm ε)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (hclear : s.val + 1 ≤ H.J_clear)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (hb : bufMidC I π C_ord c_o Qm (s.val + 1) ω pre.nextState pre.stageCuts) :
    FamPred.regularOf (Buf0.BufB P H I π (GapCLegal.stdScales H C_ord c_o)) (s.val + 1) ω
      (GapC.commitOfData pre (commitStep3 hNum h4 hR D ω s hclear pre hb)).nextState
      (GapC.commitOfData pre (commitStep3 hNum h4 hR D ω s hclear pre hb)).stageCuts :=
  ((D ω s hclear pre hb).toFam h4 (hR s) fun E hE hc => (hb.1.1 E hE hc).1).buf_next
    (Buf0.BfMid_ord P H I π) hNum hclear (Buf0.BfMid_nested_Bf P H I π (s.val + 1))
    ((D ω s hclear pre hb).carries h4 (hR s) hKc hS fun E hE hc => (hb.1.1 E hE hc).1) hb.1

omit [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] in
/-- Every commit keeps the clause `FamAuxPending`. -/
theorem famAuxPending_commit {ω : FullOmega H.L H.m PrivCoord PrivVal} {s k : ℕ}
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s)
    (D : GapC.CommitStepData P H (fullOmegaTrueSign ω) s pre)
    (h : MasterRepair3.FamAuxPending k ω pre.nextState pre.stageCuts) :
    MasterRepair3.FamAuxPending k ω (GapC.commitOfData pre D).nextState
      (GapC.commitOfData pre D).stageCuts := fun E hE hc => by
  rw [GapC.commitOfData_nextState]
  exact GapA.Exec.auxPending_updateActiveR _ _ _
    (GapA.Exec.auxPending_commit _ _ _ _ _ (h E hE fun hh => hc (D.cuts_sup hh)))

end Commit

/-! ## 2. The core at the canonical stage-0 datum -/

section Core

variable {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q)
  (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc)

/-- Buffer profile with exponent `α / 2`. -/
abbrev profile3 {α : ℝ} (hα : 0 < α) : Buf0.Par :=
  Buf0.Par.ofExp q (α / 2) (by linarith) hq_lt1 (by positivity)

/-- Displacement budget of the second reset at stage `s + 1`. -/
def budget3 {P : ScaleParams} (H : HorizonConfig P) (α Cθ : ℝ) (s : ℕ) : ℝ :=
  Cθ * (H.clock (s + 1) ^ α * Real.log (2 / H.clock (s + 1)))

/-- **`σ`-threshold for the concrete core, the geometry and the heat trials.** It depends on the
band, `q`, `Nc`, `B0` and the constants only.  The tile thresholds of Part A are not included. -/
def sigma3 (B0 : ℕ) (α Cθ Kc C_g C_ord c_o : ℝ) : ℝ :=
  min (min (Buf0.finalSigma a b q α Cθ Kc)
      (Real.sqrt (GapCLegal.installThresh q C_g C_ord c_o 2) / 2))
    (min (GapC.geoSigma q C_g C_ord c_o) (GapB.heatSigmaExec ha hab hb q hq_lo hq_lt1 Nc hNc B0))

theorem sigma3_pos (B0 : ℕ) {α Cθ Kc C_g C_ord c_o : ℝ} (hα : 0 < α) (hCθ : 0 < Cθ) (hKc : 0 ≤ Kc)
    (hCg : 0 ≤ C_g) (hCo : 1 ≤ C_ord) (hco : 0 < c_o) :
    0 < sigma3 ha hab hb q hq_lo hq_lt1 Nc hNc B0 α Cθ Kc C_g C_ord c_o :=
  have hq0 : 0 < q := by linarith
  lt_min (lt_min (Buf0.finalSigma_pos ha hab hb q hq_lo hq_lt1 hα hCθ hKc)
      (half_pos (Real.sqrt_pos.mpr
        (GapCLegal.installThresh_pos hq0 hq_lt1 hCg hCo hco (by norm_num)))))
    (lt_min (GapC.geoSigma_pos hq0 hq_lt1 hCg hCo hco)
      (GapB.heatSigmaExec_pos ha hab hb q hq_lo hq_lt1 Nc hNc B0))

variable (σ_exec σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))

/-- The numerical inclusions of the band parameters. -/
abbrev incl3 : Buf0.Incl (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) :=
  Buf0.multiscale_incl ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 (lt_of_lt_of_le hσ_lt (min_le_right _ _))

variable (H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt))
  (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b)))

/-- The smallness facts of `coreOfConcrete` from `σ ≤ sigma3 …`, for every horizon. -/
theorem small3 {B0 : ℕ} {α Cθ Kc C_g C_ord c_o : ℝ} (hα : 0 < α) (hCθ : 0 < Cθ) (hKc : 0 ≤ Kc)
    (hCg : 0 ≤ C_g) (hCo : 1 ≤ C_ord) (hco : 0 < c_o) (hco1 : c_o ≤ 1)
    (hσ : σ ≤ sigma3 ha hab hb q hq_lo hq_lt1 Nc hNc B0 α Cθ Kc C_g C_ord c_o) :
    GapCLegal.InstallNumerics _ H (GapCLegal.stdScales H C_ord c_o) ∧ H.clock 0 ≤ 1 / 4 ∧
      (∀ s, Buf0.AllRooms _ H (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
        (profile3 q hq_lo hq_lt1 hα) s (budget3 H α Cθ s)) ∧
      Buf0.CoreSmall (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
        (profile3 q hq_lo hq_lt1 hα) Kc := by
  have hq0 : 0 < q := by linarith
  have h1 : σ ≤ Buf0.finalSigma a b q α Cθ Kc := hσ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : σ ≤ Real.sqrt (GapCLegal.installThresh q C_g C_ord c_o 2) / 2 :=
    hσ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcl : H.clock 0 ≤ GapCLegal.installThresh q C_g C_ord c_o 2 := GapC.clock_zero_le_of_sigma H
    (GapCLegal.installThresh_pos hq0 hq_lt1 hCg hCo hco (by norm_num)).le h2
  have hall := Buf0.multiscale_all_rooms ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0
    (lt_of_lt_of_le hσ_lt (min_le_right _ _)) hα hCθ hKc h1 H
  exact ⟨GapCLegal.installNumerics_std hCo hco hco1 hcl,
    hcl.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (GapC.geoClockNum_le hq0 hq_lt1 hCg)),
    fun s => hall.2 s _ (H.clock_pos (s + 1)) (Buf0.clock_succ_le H s), hall.1⟩

/-- **The per-horizon core from the concrete predicates.** -/
def coreOfConcrete {α Cθ Kc C_ord c_o : ℝ} (hα : 0 < α) (hKc : 0 ≤ Kc)
    (hNum : GapCLegal.InstallNumerics _ H (GapCLegal.stdScales H C_ord c_o)) (h4 : H.clock 0 ≤ 1 / 4)
    (hR : ∀ s, Buf0.AllRooms _ H (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
      (profile3 q hq_lo hq_lt1 hα) s (budget3 H α Cθ s))
    (hS : Buf0.CoreSmall (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
      (profile3 q hq_lo hq_lt1 hα) Kc)
    {PrivCoord : Type} [iF : Fintype PrivCoord] [iD : DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [iFV : ∀ c, Fintype (PrivVal c)] [iDV : ∀ c, DecidableEq (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (privSite : PrivCoord → Torus3D H.L)
    (K : GapA.SweepConsts) (Q Qm : FamPred H PrivCoord PrivVal)
    (X : GapA.SweepExecutionB2 _ H PrivCoord PrivVal P_priv privSite K
      (bufC (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
        (profile3 q hq_lo hq_lt1 hα) C_ord c_o Q)
      (bufMidC (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
        (profile3 q hq_lo hq_lt1 hα) C_ord c_o Qm))
    (hQ0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal,
      Q 0 ω (initStageState _ H (bandS0 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0))
        (bandS0 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0).initCuts)
    (D : CommitFamily3 (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
      (profile3 q hq_lo hq_lt1 hα) C_ord c_o Qm (budget3 H α Cθ))
    (hQc : ∀ ω s hclear pre hb', Q (s.val + 1) ω
      (GapC.commitOfData pre (commitStep3 hNum h4 hR D ω s hclear pre hb')).nextState
      (GapC.commitOfData pre (commitStep3 hNum h4 hR D ω s hclear pre hb')).stageCuts) :
    StageCoreB3 (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) H
      (bandS0 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H ht0) where
  PrivCoord := PrivCoord
  instFin := iF
  instDec := iD
  PrivVal := PrivVal
  instFinVal := iFV
  instDecVal := iDV
  P_priv := P_priv
  privSite := privSite
  K := K
  Buf := _
  BufMid := _
  X := X
  hbuf0 := fun ω => ⟨Buf0.multiscale_buf0_family ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0
    (lt_of_lt_of_le hσ_lt (min_le_right _ _)) H ht0 _ _ ω, hQ0 ω⟩
  commit := commitStep3 hNum h4 hR D
  commit_buf := fun ω s hclear pre hb' =>
    ⟨commitStep3_buf hNum h4 hR hKc hS D ω s hclear pre hb', hQc ω s hclear pre hb'⟩

end Core

end

end Anderson3D.FullAssemblyRepaired3
