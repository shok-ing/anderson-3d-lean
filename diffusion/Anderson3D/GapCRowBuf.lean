import Anderson3D.GapCRowPoint
import Anderson3D.MasterRepair3Room

/-!
# Part C, rows after a commit, part 12: the inputs of the commit core from the mid-stage buffer

For any single output `pre` with the mid-stage predicate `bufMidC`, off the cuts `clrCuts` of the
clearing decisions:

* `clr_geometry` : collapsed metric and active fraction after the commit;
* `commitRows_of_buf` : `CommitRows`;
* `poleCuts` : a finite set containing the terminal poles of every committed state (one representative
  per cell), and `termBlock_of_poleCuts` : the terminal block is invertible off it.

No hypothesis on the replay of the whole run is used.
-/

namespace Anderson3D.GapCRow

open Set
open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.AdaptiveHeat
open Anderson3D.SweepReset
open Anderson3D.HeatExec Anderson3D.ResetGeom Anderson3D.Multiscale Anderson3D.GapB Anderson3D.GapBIn
open Anderson3D.Multiscale.MasterRepair3 Anderson3D.FullAssemblyRepaired3
open Anderson3D.GapCGlue Anderson3D.GapALegal Anderson3D.GapCLegal
open AndersonTools AndersonTools.Freedman

noncomputable section

/-! ## 1. Terminal poles depend on the terminal set and the terminal reports only -/

/-- `termPoles` as a function of the terminal set and the reports. -/
def polesOf {L : ℕ} [NeZero L] (T : Finset (Torus3D L)) (a : Torus3D L → ℝ) : Finset ℝ :=
  (ResetGeom.polyRe (ResetGeom.energyPolyMat
    (Matrix.of fun i j : {x // x ∈ T} =>
      ((torusNegAdjReal L i.1 j.1 + if i = j then a i.1 else 0 : ℝ) : ℂ))).det).roots.toFinset

lemma termPoles_eq {L : ℕ} [NeZero L] (st : GlobalStageState L) :
    termPoles st = polesOf st.terminalSet fun i => (st.site i).a := rfl

lemma termPoles_cst_congr {L : ℕ} [NeZero L] {σ : ℝ} {η : Torus3D L → Bool}
    {st st' : GlobalStageState L} {V V' F F' : Finset (Torus3D L)} (hV : V = V')
    (hk : ∀ x, (st.site x).kind = (st'.site x).kind) (ha : ∀ x, (st.site x).a = (st'.site x).a) :
    termPoles (cst σ η st V F) = termPoles (cst σ η st' V' F') := by
  subst hV
  have hT : (cst σ η st V F).terminalSet = (cst σ η st' V F').terminalSet := by
    rw [applySimultaneousCommit_terminalSet, applySimultaneousCommit_terminalSet]
    congr 1
    ext x
    simp only [GlobalStageState.terminalSet, Finset.mem_filter, Finset.mem_univ, true_and, hk]
  have hA : (fun i => ((cst σ η st V F).site i).a) = fun i => ((cst σ η st' V F').site i).a := by
    funext x
    simp only [applySimultaneousCommit]
    split_ifs <;> simp [ha]
  rw [termPoles_eq, termPoles_eq, hT, hA]

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m}
  (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
  (node : Torus3D H.L → Finset ℝ) (B0 : ℕ) (C : ℝ)

/-! ## 2. The finite set of poles -/

/-- Committed state at `E` for the installed set of the glue with cuts `U`. -/
abbrev cstAt (U : Finset ℝ) (E : ℝ) : GlobalStageState H.L :=
  cst P.σ (fullOmegaTrueSign ω) (pre.nextState E) (clrV pre node B0 C U E) (clrF pre node B0 C U E)

/-- Terminal poles of the committed states, one representative energy for each cell of `clrCuts`. -/
def poleCuts : Finset ℝ :=
  (cellIdx P (clrCuts pre node B0)).biUnion fun lo =>
    termPoles (cstAt pre node B0 C (clrCuts pre node B0)
      (repEnergy (clrCuts pre node B0) lo (cellEnd P (clrCuts pre node B0) lo)))

variable {pre node B0 C}

omit [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] in
/-- A cell of a set of cuts containing those of `pre` is contained in a cell of `pre`. -/
lemma sameCell_mono' {U U' : Finset ℝ} (h : U ⊆ U') {E e : ℝ} (hs : Replay.sameCell U' E e) :
    Replay.sameCell U E e := fun c hc => hs c (h hc)

theorem termPoles_sub_poleCuts (hreg : FamRegular (s.val + 1) ω pre.nextState pre.stageCuts)
    (hrc : RecConst pre node) {U : Finset ℝ} (hsub : clrCuts pre node B0 ⊆ U) {E : ℝ}
    (hE : E ∈ Ioo P.u P.v) (hEU : E ∉ U) :
    termPoles (cstAt pre node B0 C U E) ⊆ poleCuts pre node B0 C := by
  have hE0 : E ∉ clrCuts pre node B0 := fun h => hEU (hsub h)
  obtain ⟨hcell, hEc⟩ := cell_of_sameCell hE hE0
  set lo := kLo P {x | Replay.sameCell (clrCuts pre node B0) E x} with hlo
  set hi := kHi P {x | Replay.sameCell (clrCuts pre node B0) E x} with hhi
  obtain ⟨h1, h2⟩ := repEnergy_spec (clrCuts pre node B0) hcell.bounds.2.1
  set e := repEnergy (clrCuts pre node B0) lo hi with he
  have hs : Replay.sameCell (clrCuts pre node B0) E e := sameCell_of_isCell hcell hEc h1
  have hs' : Replay.sameCell pre.stageCuts E e := sameCell_mono' stageCuts_sub_clrCuts hs
  have hV : clrV pre node B0 C U E = clrV pre node B0 C (clrCuts pre node B0) e := by
    rw [clrV_eq hrc hsub hE hEU, ← clrV_eq hrc subset_rfl hE hE0]
    exact clrV_const hs
  have hp : termPoles (cstAt pre node B0 C U E) =
      termPoles (cstAt pre node B0 C (clrCuts pre node B0) e) :=
    termPoles_cst_congr hV (fun x => hreg.kind_const E hE e (hcell.sub h1) hs' x)
      (fun x => hreg.a_const E hE e (hcell.sub h1) hs' x)
  rw [hp]
  intro c hc
  refine Finset.mem_biUnion.mpr ⟨lo, hcell.1, ?_⟩
  rw [← hcell.2]
  exact hc

/-- **The terminal block after the commit is invertible** off `poleCuts`. -/
theorem termBlock_of_poleCuts (hreg : FamRegular (s.val + 1) ω pre.nextState pre.stageCuts)
    (hrc : RecConst pre node) {U : Finset ℝ} (hsub : clrCuts pre node B0 ⊆ U) {E : ℝ}
    (hE : E ∈ Ioo P.u P.v) (hEU : E ∉ U) (hEp : E ∉ poleCuts pre node B0 C) :
    IsUnit (termBlockReal (cstAt pre node B0 C U E)).det := by
  refine termBlock_unit fun h => hEp (termPoles_sub_poleCuts hreg hrc hsub hE hEU ?_)
  have hEE : (pre.nextState E).E = E :=
    hreg.energy E hE fun h => hEU (hsub (stageCuts_sub_clrCuts (by exact_mod_cast h)))
  rwa [hEE] at h

/-! ## 3. Geometry and `CommitRows` -/

variable {I : Buf0.Incl P} {π : Buf0.Par} {C_ord c_o : ℝ} {Qm : FamPred H PrivCoord PrivVal}

/-- **Collapsed metric and active fraction after the commit.** -/
theorem clr_geometry (hNum : InstallNumerics P H (stdScales H C_ord c_o)) (h4 : H.clock 0 ≤ 1 / 4)
    (hok : HeatEntryClockOK P (H.clock (s.val + 1))) (hJ : s.val + 1 ≤ H.J_clear)
    (hb : bufMidC I π C_ord c_o Qm (s.val + 1) ω pre.nextState pre.stageCuts)
    (hrc : RecConst pre node) {U : Finset ℝ} (hsub : clrCuts pre node B0 ⊆ U) {E : ℝ}
    (hE : E ∈ Ioo P.u P.v) (hEU : E ∉ U) :
    (∀ x y : Torus3D H.L,
      (torusL1Dist H.L x y : ℝ) / 2 - P.C_met * H.clock (s.val + 1) ^ (-(103 / 100 : ℝ)) ≤
        collapsedDist H.L (cstAt pre node B0 C U E).terminalSet x y) ∧
      H.L ^ 3 ≤ 2 * (cstAt pre node B0 C U E).activeSet.card := by
  have hF : E ∉ pre.stageCuts := fun h => hEU (hsub (stageCuts_sub_clrCuts h))
  obtain ⟨hst, hleg⟩ := pre.legal_next E hE hF
  have ht : (pre.nextState E).t = H.clock (s.val + 1) := by rw [hleg.t_eq, hst]
  obtain ⟨Q, -⟩ := rule_of_dec (node := node) (B0 := B0) (C := C) hok hE hF
  have hm := (hb.1.1 E hE (by exact_mod_cast hF)).1.met
  have hcov : InstallCover H.L (stdScales H C_ord c_o) (outIndex H (s.val + 1))
      (cstAt pre node B0 C U E).terminalSet := by
    rw [applySimultaneousCommit_terminalSet, clrV_eq hrc hsub hE hEU]
    exact commit_cover hJ hm (clrInstall_std Q ht h4)
  exact ⟨cover_metric hNum s.isLt hcov, cover_active_frac hNum s.isLt _ hcov⟩

/-- **`CommitRows` from the mid-stage buffer.** -/
theorem commitRows_of_buf (hNum : InstallNumerics P H (stdScales H C_ord c_o)) (h4 : H.clock 0 ≤ 1 / 4)
    (hok : HeatEntryClockOK P (H.clock (s.val + 1))) (hJ : s.val + 1 ≤ H.J_clear)
    (hS : RowSmall P (H.clock (s.val + 1))) (hT : RowTail P (H.clock (s.val + 1)))
    (hb : bufMidC I π C_ord c_o Qm (s.val + 1) ω pre.nextState pre.stageCuts)
    (hrc : RecConst pre node) (hC : 0 ≤ C) {U : Finset ℝ} (hsub : clrCuts pre node B0 ⊆ U) {E : ℝ}
    (hE : E ∈ Ioo P.u P.v) (hEU : E ∉ U) :
    Nonempty (CommitRows P H (fullOmegaTrueSign ω) (pre.nextState E)
      (clrV pre node B0 C U E) (clrF pre node B0 C U E) (fun _ => True) (cOut P C)) :=
  commitRows_of_pre hok hE
    (hb.1.2.energy E hE fun h => hEU (hsub (stageCuts_sub_clrCuts (by exact_mod_cast h))))
    hrc hsub hEU hC hS hT (clr_geometry hNum h4 hok hJ hb hrc hsub hE hEU).1

end

end Anderson3D.GapCRow
