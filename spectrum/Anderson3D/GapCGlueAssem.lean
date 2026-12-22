import Anderson3D.GapCGlueNum
import Anderson3D.GapCGlueRun
import Anderson3D.GapAExec2StoredRun
import Anderson3D.GapASchedLink3

/-!
# Part C glue: the failure event in the sweep data of the stored run

The cylinder clause of `ordFail` needs `ExSound`, which comes from the assembled run; the assembled run
is built from sweep data which contain that clause.  The run does not depend on the event, so the order is

1. `noFail G`: the sweep data with the empty event (`emptyFail_supp`, `emptyFail_cyl`);
2. `exSound_ofRun`: `ExSound` from `RunSound` of any run which follows the stored decisions, in
   particular the run built from `noFail G`; its statement does not mention that run except for the
   finite set of excluded energies;
3. `schedOrdData`: the sweep data with the event `ordFail`.

`runNumFailCharged_stored`: `RunNumFailCharged` for the run built from data whose event contains
`ordFail`.
-/

namespace Anderson3D.GapCGlue

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapC
open Anderson3D.GapA Anderson3D.GapALegal Anderson3D.Buf0 Anderson3D.GapAReset2
open Anderson3D.GapCLegal Anderson3D.FullAssemblyRepaired3 Anderson3D.Stage0Discharge
open Anderson3D.Multiscale.MasterRepair3
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord]
  [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {privSite : PrivCoord → Torus3D H.L}

/-! ## 1. Sweep data with a given event -/

omit [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] in
/-- Support clause of the empty event. -/
lemma emptyFail_supp (S : Finset (FullCoord H.L H.m PrivCoord)) :
    ResetGeom.dependsOnlyOn S (∅ : Finset (FullOmega H.L H.m PrivCoord PrivVal)) := fun _ _ _ =>
  ⟨fun h => absurd h (Finset.notMem_empty _), fun h => absurd h (Finset.notMem_empty _)⟩

/-- Cylinder clause of the empty event, for every count and every nonnegative factor. -/
lemma emptyFail_cyl (N : FullOmega H.L H.m PrivCoord PrivVal → ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ (α : Type) (_ : Fintype α) (A : Finset α)
      (C Fail : α → Finset (FullOmega H.L H.m PrivCoord PrivVal)),
      (∀ ω, (A.filter fun a => ω ∈ C a).card = N ω) ∧
      (∀ a ∈ A, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (Fail a) ≤
        b * (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (C a)) ∧
      (∅ : Finset (FullOmega H.L H.m PrivCoord PrivVal)) ⊆ A.biUnion Fail :=
  cover_pad (∅ : Finset Unit) (fun _ => ∅) (fun _ => ∅) N (fun ω => by simp) _ hb
    (fun A => Replay.FiniteProductSpace.eventProb_nonneg _ A)
    (by simp [Replay.FiniteProductSpace.eventProb]) (fun _ h => absurd h (Finset.notMem_empty _))
    fun _ h => absurd h (Finset.notMem_empty _)

/-- **The sweep data with the empty failure event.** -/
def noFail {K : SweepConsts} (G : SweepDagData P H P_priv privSite K) :
    SweepDagData P H P_priv privSite K :=
  { G with
    ordNumFail := fun _ _ => ∅
    ordNumFail_supp := fun _ _ => emptyFail_supp _
    ordNumFail_cyl := fun _ _ => emptyFail_cyl _ (Real.exp_pos _).le }

/-! ## 2. Soundness on the exact run -/

section Sound

variable {S0 : Stage0StartData P H} {J : RepairedStageReplayInputs P H}
  {R : RunCommitData P H S0 J} {I : SchedInp P H} {F : SeedFam J.P_priv I J.privSite} {A_pass : ℝ}
  {signOf : GlobalStageState H.L → Torus3D H.L → Bool}
  {D : RunLoc fun s : Fin H.m => sched F A_pass signOf s}
  {rad b : Fin H.m → ℝ} {B0 : ℕ} {C0 : ℝ}

/-- **`ExSound` from any run which follows the stored decisions.**  The excluded energies are the final
cuts of that run. -/
theorem exSound_ofRun (hD : RunLocOK D P.u P.v) (hR : RunFollows R D rad b B0 C0)
    (h0 : ∀ E ∈ Set.Ioo P.u P.v, E ∉ S0.initCuts →
      HasRec (initStageState P H S0 E) (fun x => ⟨eraseExact (D.r0 E x), 1, false⟩))
    (hS : RunSound F A_pass signOf
      (fun ω s _ E => sweepDec (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) E) S0) :
    ExSound D (resetRoot rad) (resetRoot b) (initStageState P H S0)
      (repairedFinalCuts P H S0 J) :=
  fun ω s _ hE hn => exSound_of_runSound hD hR h0 hS ω s hE hn

end Sound

/-! ## 3. The sweep data with the event `ordFail` -/

variable {I : SchedInp P H} {F : SeedFam P_priv I privSite} {A_pass : ℝ}

/-- **The sweep data of the concrete schedule with the event `ordFail`**, from the replay cuts of any
sweep data `G`. -/
def schedOrdData {K : SweepConsts} (G : SweepDagData P H P_priv privSite K) (B0 : ℕ) (C : ℝ)
    {T : StoredData I} (hT : StoredDataOK T) (S0 : Stage0StartData P H)
    (ht : H.clock 0 ≤ GapBIn.radT I.B P.Nc P.q)
    (h1 : ∀ s x, ∀ y ∈ (T.reset1 s).Nb x,
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ))
    (h2 : ∀ s x, ∀ y ∈ (T.reset2 s).Nb x,
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ))
    {e1 e2 : ResetFun H} {st0 : ℝ → GlobalStageState H.L}
    {bad : FullOmega H.L H.m PrivCoord PrivVal → Finset ℝ}
    (h0 : ∀ ω, ∀ E ∈ Set.Ioo P.u P.v, E ∉ bad ω → HasRec (st0 E)
      fun x => ⟨eraseExact ((schedRunLoc F A_pass B0 C T S0).r0 E x), 1, false⟩)
    (hsnd : ExSound (schedRunLoc F A_pass B0 C T S0) e1 e2 st0 bad)
    (hb : TrialFailBound (schedRunLoc F A_pass B0 C T S0) e1 e2 st0 bad
      fun s => Real.exp (-K.c_fail * (H.clock (s.val + 1)) ^ (-K.γ_fail)))
    (hcut : ∀ ω (s : Fin H.m) (y : Torus3D H.L),
      runTileCuts (schedRunLoc F A_pass B0 C T S0) ω s ((I.grid s).tileOf y) ⊆
        ((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds (.prelimReset s y)).biUnion
          (G.dagCuts ω)) :
    SweepDagData P H P_priv privSite K :=
  { G with
    ordNumFail := ordFail (schedRunLoc F A_pass B0 C T S0)
    ordNumFail_supp := schedOrdFail_supp F A_pass B0 C hT S0 ht h1 h2
    ordNumFail_cyl := ordFail_cyl_contract (schedRunLocOK F A_pass B0 C hT S0) (fun _ _ => rfl) h0 hsnd
      hb hcut }

/-! ## 4. The charge on the run built from the data -/

section Charge

variable {K : ℝ} {RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s}
  {Ic : Incl P} {π : Par} {C_ord c_o C₁ : ℝ} {Qf Qfm : FamPred H PrivCoord PrivVal} {KS : SweepConsts}
  (hD : RunLocOK RL P.u P.v)
  (hmap : StageMap Ic π C_ord c_o C₁ (recAnd RL Qf) (recAndM RL Qfm) (storedExec RL (stdRad H K ·.val)))
  (hC₁ : 0 < C₁) (hcl : H.clock 0 ≤ sharpClock P.q C₁)
  (hx : ∀ s : Fin H.m, ¬ s.val + 1 ≤ H.J_clear → ∀ ω st cuts, Qfm (s.val + 1) ω st cuts →
    Qf (s.val + 1) ω st cuts)
  (cellBound : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → ℕ)
  (G : SweepDagData P H P_priv privSite KS)
  (CM : FamCommit P H PrivCoord PrivVal (bufC Ic π C_ord c_o (ExtraQ π (recAnd RL Qf)))
    (bufMidC Ic π C_ord c_o (ExtraQm π C₁ (recAndM RL Qfm))))
  (S0 : Stage0StartData P H)
  (hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal,
    bufC Ic π C_ord c_o (ExtraQ π (recAnd RL Qf)) 0 ω (initStageState P H S0) S0.initCuts)
  (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite
    (swOfF (storedB2 hD hmap hC₁ hcl hx cellBound G).toSweepProbData
      (storedB2 hD hmap hC₁ hcl hx cellBound G).toFamSweep CM S0 hbuf0))

/-- **`RunNumFailCharged` for the run of the stored execution.** -/
theorem runNumFailCharged_stored (h : ∀ s y, ordFail RL s y ⊆ G.ordNumFail s y) :
    RunNumFailCharged (J := inputsOfF (storedB2 hD hmap hC₁ hcl hx cellBound G).toSweepProbData
      (storedB2 hD hmap hC₁ hcl hx cellBound G).toFamSweep CM S0 hbuf0 ht) F A_pass stageSign
      (fun ω s _ E => sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E) S0 := by
  refine runNumFailCharged_of_ord (J := inputsOfF (storedB2 hD hmap hC₁ hcl hx cellBound G).toSweepProbData
    (storedB2 hD hmap hC₁ hcl hx cellBound G).toFamSweep CM S0 hbuf0 ht) (D := RL) hD
    (fun _ _ _ _ => rfl) (fun ω s E hE hn => ?_) (fun ω s x c hc => ?_) h
  · rw [runSweepOut_eq_famRun _ _ CM S0 hbuf0 ht ω s.val s.isLt] at hn
    rw [repairedRun_eq_famRun _ _ CM S0 hbuf0 ht ω s.val s.isLt.le]
    exact (famRun (storedB2 hD hmap hC₁ hcl hx cellBound G).toFamSweep CM S0 hbuf0 ω s.val
      s.isLt.le).buf.2.rest.1.1 E hE fun h' => hn (execCutsM_mono _ ω s _ _ h')
  · rw [runSweepOut_eq_famRun _ _ CM S0 hbuf0 ht ω s.val s.isLt]
    exact Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, hc⟩))

end Charge

end

end Anderson3D.GapCGlue
