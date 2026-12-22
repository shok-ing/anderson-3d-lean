import Anderson3D.GapASchedCell
import Anderson3D.GapTransInd
import Anderson3D.GapAExec2Sign
import Anderson3D.GapALegalRowStage

/-!
# Part A: soundness of the stored sweep of the concrete run

`stdRun_sound`: `GapTrans.soundPrefixes_stored` for one stage of the concrete stored run and a buffered
entering family.  Proved here from the family: the schedule is valid, the stored records are those of the
entering state, the energy label, the planned signs, the coordinates and the stored precision at entry, the
cells of the tile cuts.  Inputs: the fixed data `TrialFix` of the trials, and, at each position `j` from the
positions before `j`, the entry facts of both trials and the retry bound.  Its first conclusion is the
soundness input of `stdRun_exSound`.
-/

namespace Anderson3D.GapA.Sched

open Set
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale Anderson3D.SweepReset
open Anderson3D.GapA.Exec Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.GapTrans Anderson3D.GapALegal
open Anderson3D.GapCRow Anderson3D.GapAReset2 Anderson3D.OrdinaryTile.GapAPre
open Anderson3D.Multiscale.MasterRepair3 Anderson3D.FullAssemblyRepaired3 Anderson3D.Buf0
open AndersonTools

noncomputable section

section Init

variable {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {s : ℕ}

/-- The initial accumulator carries clean stored records of the entering state. -/
lemma storedEq_start (sch : SweepSchedule P H Ω s) {st : GlobalStageState H.L} {r : Torus3D H.L → SRec}
    (h : HasRec st r) (hc : Clean (H := H) r) : StoredEq sch (SweepAccM.init sch.nT st) r where
  site := h
  mass := fun i _ => (hc i).1.symm
  guard := fun i => by
    rw [(hc i).2]
    exact ⟨fun h => Bool.noConfusion h, fun h => absurd h (Finset.notMem_empty i)⟩

/-- The least slack of the buffers is nonnegative. -/
lemma gapMin_nn (Ic : Buf0.Incl P) : 0 ≤ gapMin P := by
  unfold gapMin
  simp only [le_min_iff]
  exact ⟨sub_nonneg.2 Ic.hcr, sub_nonneg.2 Ic.hCr, sub_nonneg.2 Ic.hcA, sub_nonneg.2 Ic.hCA, by norm_num,
    P.hMaux_pos.le, sub_nonneg.2 Ic.hcκ, sub_nonneg.2 Ic.hCκ, sub_nonneg.2 Ic.hCsp, sub_nonneg.2 Ic.hcbroad,
    sub_nonneg.2 Ic.hCbroad⟩

end Init

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord]
  [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {privSite : PrivCoord → Torus3D H.L} {I : SchedInp P H}

/-- **Soundness and committed trials of stage `s` of the concrete stored run**, for a buffered entering
family, off the cuts of the stage. -/
theorem stdRun_sound (F : SeedFam P_priv I privSite) {A_pass : ℝ} {B0 : ℕ} {C c' D₁ D₂ : ℝ}
    {S0 : Stage0StartData P H} {Ic : Buf0.Incl P} {π : Buf0.Par} {C_ord c_o : ℝ}
    {Qf : FamPred H PrivCoord PrivVal} (rad : Fin H.m → ℝ) (hS : SweepSmall P H)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) {st_in : ℝ → GlobalStageState H.L}
    {prevCuts : Finset ℝ}
    (hb : bufC Ic π C_ord c_o (ExtraQ π (recAnd (stdRun F A_pass B0 C c' D₁ D₂ S0) Qf)) s ω st_in prevCuts)
    {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hn : E ∉ (execCutsM (storedExec (stdRun F A_pass B0 C c' D₁ D₂ S0) rad) ω s st_in prevCuts : Set ℝ))
    {X δ η C1 u0 ρ₀ N : ℝ} {K : RowConst} {c ν ρ r : ℝ} {nB : ℕ}
    (hF : ∀ (k : Fin (I.grid s).nT) (aux : Bool), TrialFix (I.cfg s k aux) (schedBox I s k) X δ
      (4 * (H.clock s.val) ^ (5000 : ℕ)) η A_pass C1 u0 ρ₀ N K c ν ρ r ((H.clock s.val) ^ (6000 : ℕ))
      (resetK c' (H.clock s.val)) nB)
    (hent : ∀ j (hj : j < (sched F A_pass stageSign s).order.length),
      SoundBefore (sched F A_pass stageSign s) ω ((storedExec (stdRun F A_pass B0 C c' D₁ D₂ S0) rad).dec
        ω s st_in E) (st_in E) j →
      let acc := prefixAccM (sched F A_pass stageSign s) ω
        ((storedExec (stdRun F A_pass B0 C c' D₁ D₂ S0) rad).dec ω s st_in E) (st_in E) j
      EntryFacts ((sched F A_pass stageSign s).cfg (sched F A_pass stageSign s).order[j]) X η A_pass u0 K.b
        acc.st acc.mass (stageSign acc.st))
    (hent' : ∀ j (hj : j < (sched F A_pass stageSign s).order.length),
      SoundBefore (sched F A_pass stageSign s) ω ((storedExec (stdRun F A_pass B0 C c' D₁ D₂ S0) rad).dec
        ω s st_in E) (st_in E) j →
      let acc := prefixAccM (sched F A_pass stageSign s) ω
        ((storedExec (stdRun F A_pass B0 C c' D₁ D₂ S0) rad).dec ω s st_in E) (st_in E) j
      let st' := rollbackM (sched F A_pass stageSign s) acc (sched F A_pass stageSign s).order[j]
      EntryFacts ((sched F A_pass stageSign s).retryCfg (sched F A_pass stageSign s).order[j]) X η A_pass u0
        K.b st' acc.mass (stageSign st'))
    (hret : ∀ j (hj : j < (sched F A_pass stageSign s).order.length),
      SoundBefore (sched F A_pass stageSign s) ω ((storedExec (stdRun F A_pass B0 C c' D₁ D₂ S0) rad).dec
        ω s st_in E) (st_in E) j →
      ((storedExec (stdRun F A_pass B0 C c' D₁ D₂ S0) rad).dec ω s st_in E
        (sched F A_pass stageSign s).order[j]).accept = false →
      RetryBound (sched F A_pass stageSign s) ω ((storedExec (stdRun F A_pass B0 C c' D₁ D₂ S0) rad).dec
        ω s st_in E) (st_in E) j hj) :
    SoundPrefixes (sched F A_pass stageSign s) ω
        ((storedExec (stdRun F A_pass B0 C c' D₁ D₂ S0) rad).dec ω s st_in E) (st_in E) ∧
      TrialsCommitted (sched F A_pass stageSign s) ω
        ((storedExec (stdRun F A_pass B0 C c' D₁ D₂ S0) rad).dec ω s st_in E) (st_in E) := by
  have hD := stdRun_ok F A_pass B0 C c' D₁ D₂ S0
  have hn' : E ∉ (prevCuts : Set ℝ) := mem_execCuts_of_prev hn
  have hreg : FamRegular s.val ω st_in prevCuts := hb.1.2
  have hbl := (hb.1.1 E hE hn').1.buf
  have ht : (st_in E).t = H.clock s.val := by rw [hbl.legal.t_eq, hbl.stage_eq]
  have hCr := P.hcr_pos.le.trans P.hcr_le
  have hT : SweepTruth (sched F A_pass stageSign s) ω (st_in E) (planSign ω s) (planSign ω (s + 1))
      (fullOmegaTrueSign ω) :=
    sweepTruth_of_entry _ ω hS hbl (fun _ _ => rfl) (seedReads_sched F A_pass stageSign s ω)
      (hreg.sign_cons E hE hn') (hb.2.aux E hE hn')
  have h0 : StageSites P H s.val (P.C_r + 1) 0 (st_in E) :=
    stageSites_of_buffered hbl (coordMargin_Bf Ic π s (by
      rw [mul_zero]
      exact mul_nonneg (half_pos (sub_pos.2 π.hτ1)).le (gapMin_nn Ic))) (hreg.clock_eq E hE hn') (hb.2.aux E hE hn')
  exact soundPrefixes_stored s.isLt (hD.valid s) (hD.sweep s)
    (storedEq_start _ (hb.2.rest.1.1 E hE hn') (runPair_clean ω s.val E)) (hreg.energy E hE hn') hT le_rfl h0
    (by linarith) (by linarith [hS.small]) (pow_nonneg (H.clock_pos _).le _)
    (fun i hi => by have := hbl.legal.stored_prec i hi; rwa [ht] at this)
    (fun k => hF k false) (fun k => hF k true)
    (stdRun_cell F A_pass B0 C c' D₁ D₂ S0 rad ω s st_in prevCuts hE hn) hent hent' hret

end

end Anderson3D.GapA.Sched
