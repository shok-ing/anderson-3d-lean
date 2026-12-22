import Anderson3D.GapASchedLink5

/-!
# Part C glue: the buffer clause which pins an entering family to the exact run

The stage map of an execution asks for its inputs at every buffered entering family.  With the free
clauses `Qf := Pin`, `Qfm := PinM` such a family is the exact run `exState` of the stored decisions off
its cuts, so every input is a statement about the exact run.

* `Pin`, `PinM` : the clause at a stage boundary and after the first reset.
* `pin_zero`, `pin_sweep`, `pin_noclear`, `pin_commit` : they hold at the start and are preserved.
* `Pin.exAt`, `Pin.runAcc` : a pinned family in the form used by `ExSound` and `TrialFailBound`.
-/

namespace Anderson3D.GapCGlue

open Set
open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.Multiscale Anderson3D.SweepReset
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapBIn
open Anderson3D.GapCCore Anderson3D.GapCLegal Anderson3D.GapALegal Anderson3D.GapAReset2
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Multiscale.MasterRepair3
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} {PrivVal : PrivCoord → Type}
  {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}

/-- **The family is the exact run at the boundary of stage `n`**, off its cuts. -/
def Pin (RL : RunLoc sch) (S0 : Stage0StartData P H) (rad1 rad2 : Fin H.m → ℝ) :
    FamPred H PrivCoord PrivVal := fun n ω st cuts =>
  ∀ E ∈ Ioo P.u P.v, E ∉ (cuts : Set ℝ) →
    st E = exState RL P.u P.v (resetRoot rad1) (resetRoot rad2) (initStageState P H S0 E) E ω n

/-- **The family is the exact run after the sweep and first reset of stage `s`**, `n = s + 1`. -/
def PinM (RL : RunLoc sch) (S0 : Stage0StartData P H) (rad1 rad2 : Fin H.m → ℝ) :
    FamPred H PrivCoord PrivVal := fun n ω st cuts =>
  ∀ s : Fin H.m, n = s.val + 1 → ∀ E ∈ Ioo P.u P.v, E ∉ (cuts : Set ℝ) →
    st E = exMid RL P.u P.v (resetRoot rad1) E ω s (runPair RL P.u P.v ω s.val)
      (exState RL P.u P.v (resetRoot rad1) (resetRoot rad2) (initStageState P H S0 E) E ω s.val)

variable {RL : RunLoc sch} {S0 : Stage0StartData P H} {rad1 rad2 : Fin H.m → ℝ}

/-- The initial family, for any cuts. -/
theorem pin_zero (ω : FullOmega H.L H.m PrivCoord PrivVal) (cuts : Finset ℝ) :
    Pin RL S0 rad1 rad2 0 ω (initStageState P H S0) cuts := fun _ _ _ => rfl

/-- **Sweep and first reset.** -/
theorem pin_sweep {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m}
    {st_in : ℝ → GlobalStageState H.L} {prevCuts : Finset ℝ}
    (h : Pin RL S0 rad1 rad2 s.val ω st_in prevCuts) :
    PinM RL S0 rad1 rad2 (s.val + 1) ω (execNextM (storedExec RL rad1) ω s st_in)
      (execCutsM (storedExec RL rad1) ω s st_in prevCuts) := by
  intro s' hs' E hE hn
  obtain rfl : s' = s := Fin.ext (by omega)
  rw [execNextM_eq_exMid, h E hE (mem_execCuts_of_prev hn)]

/-- **A stage without clearing.** -/
theorem pin_noclear {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m}
    {st : ℝ → GlobalStageState H.L} {cuts : Finset ℝ} (hc : ¬ s.val + 1 ≤ H.J_clear)
    (h : PinM RL S0 rad1 rad2 (s.val + 1) ω st cuts) : Pin RL S0 rad1 rad2 (s.val + 1) ω st cuts := by
  intro E hE hn
  rw [h s rfl E hE hn, exState_succ]
  exact (ite_eq_right hc).symm

/-! ## The commit -/

variable [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)] {I : Buf0.Incl P} {π : Buf0.Par}
  {P₀ : ScaleParams} {C C₁ K α Cθ t₀ C_ord c_o : ℝ} (hα : α ≤ rootExp) (hCθ : 0 ≤ Cθ)
  (hK : CoreConsts P₀ (cOut P C) C₁ K Cθ t₀) (N : CoreNumA P₀ α Cθ t₀ H I π C_ord c_o) (hC : 0 ≤ C)
  (hD : RunLocOK RL P.u P.v) (B0 : ℕ)

/-- **Commit and second reset**: the hypothesis `hf` of `GapCCore.extraQ_commitRun`. -/
theorem pin_commit
    (hS : SecondNear RL B0 C K (bufMidC I π C_ord c_o
      (ExtraQm π C₁ (recAndM RL (PinM RL S0 rad1 (coreRad H K ·.val))))))
    (hcl : ∀ s, RL.clear s = clearLoc P H PrivCoord PrivVal B0 C s)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (hc : s.val + 1 ≤ H.J_clear)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (hb : bufMidC I π C_ord c_o (ExtraQm π C₁ (recAndM RL (PinM RL S0 rad1 (coreRad H K ·.val))))
      (s.val + 1) ω pre.nextState pre.stageCuts) :
    Pin RL S0 rad1 (coreRad H K ·.val) (s.val + 1) ω
      (GapC.commitOfData pre (commitStep3 N.num N.h4 N.rooms (commitRun hα hCθ hK N hC hD B0 hS)
        ω s hc pre hb)).nextState
      (GapC.commitOfData pre (commitStep3 N.num N.h4 N.rooms (commitRun hα hCθ hK N hC hD B0 hS)
        ω s hc pre hb)).stageCuts := by
  intro E hE hn
  have hsub : clrCuts pre (GapCCore.runNode RL ω s) B0 ⊆ allCuts RL B0 C ω s pre :=
    Finset.subset_union_left
  have hn' : E ∉ allCuts RL B0 C ω s pre := by exact_mod_cast hn
  have hpre : E ∉ (pre.stageCuts : Set ℝ) := by
    exact_mod_cast fun h => hn' (hsub (stageCuts_sub_clrCuts h))
  obtain ⟨h1, h2⟩ := clearVF_eq hD (hcl s) (runPair_const ω hD s.val) (hasRec_of_recQm hb.2.rest.1)
    hE hsub hn'
  have hσ : (RL.clear s).σ = P.σ := by rw [hcl s]; rfl
  have hη : (RL.clear s).η ω = fullOmegaTrueSign ω := by rw [hcl s]; rfl
  have hcom : applySimultaneousCommit (pre.nextState E) P.σ (fullOmegaTrueSign ω)
      (clrV pre (GapCCore.runNode RL ω s) B0 C (allCuts RL B0 C ω s pre) E)
      (clrF pre (GapCCore.runNode RL ω s) B0 C (allCuts RL B0 C ω s pre) E) =
      exCommit RL P.u P.v (resetRoot rad1) E ω s (runPair RL P.u P.v ω s.val)
        (exState RL P.u P.v (resetRoot rad1) (resetRoot (coreRad H K ·.val)) (initStageState P H S0 E)
          E ω s.val) := by
    unfold exCommit
    rw [h1, h2, hσ, hη, hb.2.rest.2 s rfl E hE hpre]
    rfl
  rw [GapC.commitOfData_nextState, exState_succ]
  refine (reset_congr hcom s (coreRad H K ·.val) _ _
    (mid2Val RL P.u P.v ω s (runPair RL P.u P.v ω s.val) E) (fun _ => rfl) fun _ => rfl).trans ?_
  exact (ite_eq_left hc).symm

/-! ## The form used by `ExSound` and `TrialFailBound` -/

section Sched

variable {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
  {J : SchedInp P H} {F : SeedFam P_priv J privSite} {A_pass : ℝ}
  {signOf : GlobalStageState H.L → Torus3D H.L → Bool}
  {D : RunLoc fun s : Fin H.m => sched F A_pass signOf s} {S1 : Stage0StartData P H} {r1 r2 : Fin H.m → ℝ}

/-- A pinned family in the form used by `ExSound`. -/
theorem Pin.exAt {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m}
    {st : ℝ → GlobalStageState H.L} {cuts : Finset ℝ} (h : Pin D S1 r1 r2 s.val ω st cuts) {E : ℝ}
    (hE : E ∈ Ioo P.u P.v) (hn : E ∉ (cuts : Set ℝ)) :
    st E = GapCGlue.exAt D (resetRoot r1) (resetRoot r2) (initStageState P H S1) E s ω := h E hE hn

/-- The execution before position `j` of a pinned family is `runAcc`, the form used by
`TrialFailBound`. -/
theorem Pin.runAcc {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m}
    {st : ℝ → GlobalStageState H.L} {cuts : Finset ℝ} (h : Pin D S1 r1 r2 s.val ω st cuts) {E : ℝ}
    (hE : E ∈ Ioo P.u P.v) (hn : E ∉ (cuts : Set ℝ)) (j : ℕ) :
    prefixAccM (sched F A_pass signOf s) ω
        (sweepDec (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) E) (st E) j =
      GapA.Sched.runAcc F A_pass signOf D P.u P.v (resetRoot r1) (resetRoot r2) (initStageState P H S1 E)
        E s j ω := by
  rw [h E hE hn]; rfl

end Sched

end

end Anderson3D.GapCGlue
