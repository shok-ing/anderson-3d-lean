import Anderson3D.MultiscaleInduction

/-!
# Master repair, part 0: the run-independent core of the stage replay inputs

`CommitResetExecContract.endpoint_clean_and_terminal_split` quantifies over ARBITRARY legal
stage-`H.m` families, which makes `StageReplayInputs` uninhabitable (`GapCObstruction`).  Every
other field of the three contracts is only used by the master proof through probability / covering
bounds.  This file isolates exactly those fields:

* `CoreCommitData` — the fields of `CommitResetExecContract` OTHER than the run maps
  (`runCommitReset`, `commitCuts_mono`, `commitEvalE_eq`) and the endpoint field, with the same
  names and the same types (copied verbatim);
* `ReplayCore` — `StageReplayInputs` with `cm` replaced by `CoreCommitData`.

The run itself and the endpoint property for the run's own final family are supplied separately
(`MasterRepairMaster.lean`), so the copied probability lemmas (`MasterRepairPending.lean`)
are literal re-elaborations of the originals on `ReplayCore`.
-/

namespace Anderson3D.Multiscale.MasterRepair

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open Anderson3D.Stage0Discharge
open Anderson3D.StageTrans
open AndersonTools

noncomputable section

/-- Run-independent part of `CommitResetExecContract` (fields copied verbatim). -/
structure CoreCommitData (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    (privSite : PrivCoord → Torus3D H.L)
    (sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite)
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite sw) where
  -- Deterministic geometric constants
  C_exp : ℝ
  hCexp_ge1 : 1 ≤ C_exp
  C_guard : ℝ
  hCguard_ge1 : 1 ≤ C_guard
  C_clr_rad : ℝ
  hCclr_ge1 : 1 ≤ C_clr_rad
  c_ord_cut : ℝ
  hc_ord_pos : 0 < c_ord_cut
  c_clr_cut : ℝ
  hc_clr_pos : 0 < c_clr_cut
  /-- Concrete `m`-stage pending event at stage `j ≤ H.J_clear` and site `x`:
  true iff `x` is pending at stage `j` for some open-cell energy `E` in the induced `m`-stage run. -/
  stagePendingEv : ℕ → Torus3D H.L → Finset (FullOmega H.L H.m PrivCoord PrivVal)
  /-- No pending sites at stage `0`. -/
  stagePendingEv_zero : ∀ x, stagePendingEv 0 x = ∅
  /-- **Deterministic Pending-Ancestry BFS Structure**:
  Whenever `ω ∈ stagePendingEv j x` (`1 ≤ j ≤ H.J_clear`), for ANY lookback stage `r < j`
  (taking `r = 0` when `z_0 > α z_j`), EITHER:
  (i) some recent birth leaf (ordinary/heat numerical failure or late spatial count alarm) occurs at
      stage `ℓ ∈ (r, j]` within `W_j / 2` of `x`, OR
  (ii) `r ≥ 1` and there exist `1 + ⌊e^{ν z_j}⌋` explored sites `E_exp ⊆ B₁(x, C_exp e^{(8+ν) z_j})`
       and an ancestor map `anc : Torus3D H.L → Torus3D H.L` such that for every `w ∈ E_exp`,
       `d₁(w, anc w) ≤ C_guard e^{u z_j}` and `ω ∈ stagePendingEv r (anc w)`! -/
  pending_ancestry_bfs : ∀ {j r : ℕ}, 1 ≤ j → j ≤ H.J_clear → r < j →
    ∀ (x : Torus3D H.L) (ω : FullOmega H.L H.m PrivCoord PrivVal),
    ω ∈ stagePendingEv j x →
    (∃ (s : Fin H.m) (y : Torus3D H.L),
      r < s.val + 1 ∧ s.val + 1 ≤ j ∧
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock j) ^ (-Freedman.K0Par) / 2 ∧
      (ω ∈ sw.ordNumFail s y ∨ ω ∈ ht.heatNumFail s y ∨
        ((H.clock (s.val + 1)) ^ Freedman.aPar < H.lam ∧
          fullOmegaFlips ω ∈ spatialCountAlarmFlipEvent H.L H.m (s.val + 1)
            (Nat.ceil (sw.C_chi * (H.clock (s.val + 1)) ^ (-Freedman.chiPar))) y))) ∨
    (1 ≤ r ∧ ∃ (E_exp : Finset (Torus3D H.L)) (anc : Torus3D H.L → Torus3D H.L),
      1 + Nat.floor (Real.exp (Freedman.nuPar * H.zClock j)) ≤ E_exp.card ∧
      (∀ w ∈ E_exp, (ResetGeom.torusL1Dist H.L x w : ℝ) ≤
        C_exp * Real.exp ((8 + Freedman.nuPar) * H.zClock j)) ∧
      (∀ w ∈ E_exp, (ResetGeom.torusL1Dist H.L w (anc w) : ℝ) ≤
        C_guard * Real.exp (Freedman.uPar * H.zClock j) ∧
        ω ∈ stagePendingEv r (anc w)))
  /-- **Post-Cutoff First-Abort Event**:
  for each post-cutoff stage `s` (`H.J_clear ≤ s < H.m`) and site `y`, `postCutoffAbort s y`
  covers any numerical failure or late spatial count alarm on any open cell at stage `s + 1`,
  and admits a feasible-ancestor cylinder covering (`ResetGeom.feasible_ancestor_simultaneous_failure_bound`)
  plus late spatial count alarm covering! -/
  postCutoffAbort : Fin H.m → Torus3D H.L → Finset (FullOmega H.L H.m PrivCoord PrivVal)
  postCutoffAbort_cover : ∀ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val →
    ∃ (α : Type) (_ : Fintype α) (A_all A_feas : Finset α)
      (C Fail : α → Finset (FullOmega H.L H.m PrivCoord PrivVal)),
      A_feas ⊆ A_all ∧
      (∀ ω, (A_all.filter fun a => ω ∈ C a).card ≤
        Replay.cellCount (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds
          (.prelimReset s y)).biUnion (sw.dagCuts ω))) ∧
      (∀ a ∈ A_feas,
        (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (Fail a) ≤
          Real.exp (-sw.c_tile_fail * (H.clock (s.val + 1)) ^ (-sw.γ_tile_fail)) *
            (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (C a)) ∧
      postCutoffAbort s y ⊆ A_feas.biUnion Fail ∪
        (if (H.clock (s.val + 1)) ^ Freedman.aPar < H.lam then
          liftFlipEvent (spatialCountAlarmFlipEvent H.L H.m (s.val + 1)
            (Nat.ceil (sw.C_chi * (H.clock (s.val + 1)) ^ (-Freedman.chiPar))) y)
        else ∅)

/-- `StageReplayInputs` with the commit contract replaced by its run-independent core. -/
structure ReplayCore (P : ScaleParams) (H : HorizonConfig P) where
  PrivCoord : Type
  instFin : Fintype PrivCoord
  instDec : DecidableEq PrivCoord
  PrivVal : PrivCoord → Type
  instFinVal : ∀ c, Fintype (PrivVal c)
  instDecVal : ∀ c, DecidableEq (PrivVal c)
  P_priv : Replay.FiniteProductSpace PrivCoord PrivVal
  privSite : PrivCoord → Torus3D H.L
  sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite
  ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite sw
  cm : CoreCommitData P H PrivCoord PrivVal P_priv privSite sw ht

attribute [instance] ReplayCore.instFin ReplayCore.instDec
  ReplayCore.instFinVal ReplayCore.instDecVal

/-- Every (original) `StageReplayInputs` projects to a `ReplayCore`. -/
def coreOfInputs {P : ScaleParams} {H : HorizonConfig P} (I : StageReplayInputs P H) :
    ReplayCore P H where
  PrivCoord := I.PrivCoord
  instFin := I.instFin
  instDec := I.instDec
  PrivVal := I.PrivVal
  instFinVal := I.instFinVal
  instDecVal := I.instDecVal
  P_priv := I.P_priv
  privSite := I.privSite
  sw := I.sw
  ht := I.ht
  cm :=
    { C_exp := I.cm.C_exp, hCexp_ge1 := I.cm.hCexp_ge1, C_guard := I.cm.C_guard,
      hCguard_ge1 := I.cm.hCguard_ge1, C_clr_rad := I.cm.C_clr_rad, hCclr_ge1 := I.cm.hCclr_ge1,
      c_ord_cut := I.cm.c_ord_cut, hc_ord_pos := I.cm.hc_ord_pos, c_clr_cut := I.cm.c_clr_cut,
      hc_clr_pos := I.cm.hc_clr_pos, stagePendingEv := I.cm.stagePendingEv,
      stagePendingEv_zero := I.cm.stagePendingEv_zero,
      pending_ancestry_bfs := I.cm.pending_ancestry_bfs,
      postCutoffAbort := I.cm.postCutoffAbort, postCutoffAbort_cover := I.cm.postCutoffAbort_cover }

end

end Anderson3D.Multiscale.MasterRepair
