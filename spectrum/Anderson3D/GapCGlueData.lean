import Anderson3D.GapCGlueAssem
import Anderson3D.GapAExec2DagSched

/-!
# Part C glue: the sweep data of the stored run with its failure event

`schedFailData`: the replay cuts of `schedDagData` (`GapAExec2DagSched`) with the event `ordFail`.  The
inclusion of the cuts of a tile in the cuts of the predecessors is `runTileCuts_sub_dag`.  What is left
is the soundness on the exact run (`ExSound`), the numerical bound (`TrialFailBound`) and the initial
records.  The charge of the failures on the run built from it is `runNumFailCharged_stored` with `subset_rfl`.
-/

namespace Anderson3D.GapCGlue

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapA Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapC
open Anderson3D.GapALegal Anderson3D.Buf0 Anderson3D.GapAReset2 Anderson3D.GapBIn
open Anderson3D.GapCLegal Anderson3D.FullAssemblyRepaired3 Anderson3D.Stage0Discharge
open Anderson3D.Multiscale.MasterRepair3
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord]
  [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {privSite : PrivCoord → Torus3D H.L} {I : SchedInp P H} (F : SeedFam P_priv I privSite) (A_pass : ℝ)
  (B0 : ℕ) (Cc : ℝ) {T : StoredData I}

/-- **The event `ordFail` in any sweep data with the replay cuts `dagCutsOf`.** -/
def schedFailData {K : SweepConsts} (G : SweepDagData P H P_priv privSite K) (hT : StoredDataOK T)
    (S0 : Stage0StartData P H) (hG : G.dagCuts = dagCutsOf (schedRunLoc F A_pass B0 Cc T S0))
    (ht : H.clock 0 ≤ radT I.B P.Nc P.q) (htd : H.clock 0 ≤ dagT I.B)
    (h1 : ∀ s x, ∀ y ∈ (T.reset1 s).Nb x,
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ) / 2)
    (h2 : ∀ s x, ∀ y ∈ (T.reset2 s).Nb x,
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ) / 2)
    {e1 e2 : ResetFun H} {st0 : ℝ → GlobalStageState H.L}
    {bad : FullOmega H.L H.m PrivCoord PrivVal → Finset ℝ}
    (h0 : ∀ ω, ∀ E ∈ Set.Ioo P.u P.v, E ∉ bad ω → HasRec (st0 E)
      fun x => ⟨eraseExact ((schedRunLoc F A_pass B0 Cc T S0).r0 E x), 1, false⟩)
    (hsnd : ExSound (schedRunLoc F A_pass B0 Cc T S0) e1 e2 st0 bad)
    (hb : TrialFailBound (schedRunLoc F A_pass B0 Cc T S0) e1 e2 st0 bad
      fun s => Real.exp (-K.c_fail * (H.clock (s.val + 1)) ^ (-K.γ_fail))) :
    SweepDagData P H P_priv privSite K :=
  schedOrdData G B0 Cc hT S0 ht
    (fun s x y hy => (h1 s x y hy).trans (half_le_self (Real.rpow_nonneg (H.clock_pos _).le _)))
    (fun s x y hy => (h2 s x y hy).trans (half_le_self (Real.rpow_nonneg (H.clock_pos _).le _)))
    h0 hsnd hb fun ω s y => by
      rw [hG]; exact runTileCuts_sub_dag F A_pass B0 Cc hT S0 htd ω s y

end

end Anderson3D.GapCGlue
