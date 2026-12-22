import Anderson3D.GapCMetric

/-!
# Part C: run-restricted provenance (for the buffered run)

The honest sweep/commit act only on buffered inputs (`Buf`), and the operators fall back to the
buffered run's own output elsewhere (MasterRepair2). The `∀`-input provenance facts
(`SweepGuardProvenance`, `CommitComponentProvenance`, `SweepInstallProvenance`,
`CommitInstallSpec`, `CommitNoNewPending`, `CommitComponentSpec`) may then fail on the fallback
branch. Here each is restricted to the inputs that actually occur in `repairedRun`:
the stage-`k` run accumulator for the sweep, and `runSweepOut … k` for the commit.

* `Run*` predicates, implied by the unrestricted ones (`*.toRun`);
* `RunCommitData`: the commit operator agrees with `commitOfData` on the run's inputs (cuts and
  next states), and from it `RunCommitNoNewPending`, `RunCommitComponentSpec`,
  `RunCommitComponentProvenance` and `RunCommitInstallSpec`;
* the `_R` copies of the BFS, abort, terminal-split and assembly theorems, ending in
  `RunGeometryContract.ofProvenanceFull_R`.
-/

namespace Anderson3D.GapC

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

/-! ## 1. Run-restricted predicates -/

/-- (P1, run-restricted) Guard provenance of the run's own sweep at stage `k → k + 1`. -/
def RunSweepGuardProvenance (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (g : ℕ → ℝ) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) (E : ℝ)
    (y : Torus3D H.L), E ∈ Set.Ioo P.u P.v →
    E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ) →
    y ∈ ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet →
    (∃ y' ∈ ((repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).state E).pendingSet,
      (ResetGeom.torusL1Dist H.L y y' : ℝ) ≤ g (k + 1)) ∨
    (∃ y'', (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤ g (k + 1) ∧
      birthLeaf P H I ⟨k, Nat.lt_of_succ_le hk⟩ y'' ω)

/-- (P2, run-restricted) Commit component provenance on the run's own sweep output. -/
def RunCommitComponentProvenance (P : ScaleParams) (H : HorizonConfig P)
    (S0 : Stage0StartData P H) (I : RepairedStageReplayInputs P H) (Rf D : ℕ → ℝ) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m)
    (hclear : k + 1 ≤ H.J_clear) (E : ℝ) (x : Torus3D H.L), E ∈ Set.Ioo P.u P.v →
    E ∉ ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
      (runSweepOut P H S0 I ω k hk)).stageCuts : Set ℝ) →
    x ∈ ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
      (runSweepOut P H S0 I ω k hk)).nextState E).pendingSet →
    x ∈ ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet ∧
    ((∃ y, (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ Rf (k + 1) ∧
        birthLeaf P H I ⟨k, Nat.lt_of_succ_le hk⟩ y ω) ∨
     ∃ X : Finset (Torus3D H.L),
       1 + Nat.floor (Real.exp (Freedman.nuPar * H.zClock (k + 1))) ≤ X.card ∧
       ∀ w ∈ X, (ResetGeom.torusL1Dist H.L x w : ℝ) ≤ D (k + 1) ∧
         w ∈ ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet)

/-- (T1, run-restricted) Ordinary installation provenance of the run's own sweep. -/
def RunSweepInstallProvenance (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) (E : ℝ)
    (v : Torus3D H.L), E ∈ Set.Ioo P.u P.v →
    E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ) →
    v ∈ ((runSweepOut P H S0 I ω k hk).nextState E).terminalSet →
    v ∉ ((repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).state E).terminalSet →
    (H.clock (k + 1)) ^ Freedman.aPar < H.lam ∧
      fullOmegaFlips ω ∈ ordInstallFlipEvent H.L H.m (k + 1)
        (Nat.ceil (I.sw.C_u * (H.clock (k + 1)) ^ (-Freedman.uPar))) v

/-- (T2, run-restricted) Commit installation rule on the run's own sweep output. -/
def RunCommitInstallSpec (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (R4 : ℕ → ℝ) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m)
    (hclear : k + 1 ≤ H.J_clear) (E : ℝ) (v : Torus3D H.L), E ∈ Set.Ioo P.u P.v →
    E ∉ ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
      (runSweepOut P H S0 I ω k hk)).stageCuts : Set ℝ) →
    v ∈ ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
      (runSweepOut P H S0 I ω k hk)).nextState E).terminalSet →
    v ∉ ((runSweepOut P H S0 I ω k hk).nextState E).terminalSet →
    ∃ y' ∈ ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet,
      (ResetGeom.torusL1Dist H.L v y' : ℝ) ≤ R4 (k + 1)

/-- Run-restricted no-new-pending property of the commit. -/
def RunCommitNoNewPending (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m)
    (hclear : k + 1 ≤ H.J_clear) (E : ℝ),
    ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
      (runSweepOut P H S0 I ω k hk)).nextState E).pendingSet ⊆
      ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet

/-- Run-restricted commit component specification. -/
def RunCommitComponentSpec (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (Rf : ℕ → ℝ) (Rc : ℕ → ℕ) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m)
    (hclear : k + 1 ≤ H.J_clear) (E : ℝ) (x : Torus3D H.L), E ∈ Set.Ioo P.u P.v →
    E ∉ ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
      (runSweepOut P H S0 I ω k hk)).stageCuts : Set ℝ) →
    x ∈ ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
      (runSweepOut P H S0 I ω k hk)).nextState E).pendingSet →
    x ∈ ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet ∧
    ((∃ y, (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ Rf (k + 1) ∧
        birthLeaf P H I ⟨k, Nat.lt_of_succ_le hk⟩ y ω) ∨
     Real.exp (Freedman.nuPar * H.zClock (k + 1)) <
       ((StageTrans.pendComp ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet
         (Rc (k + 1)) x).card : ℝ))

/-- Run-restricted sweep pending provenance (Part A). -/
def RunSweepPendingProvenance (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H)
    (Fail : Fin H.m → Torus3D H.L → Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal)) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) (E : ℝ)
    (y : Torus3D H.L), E ∈ Set.Ioo P.u P.v →
    E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ) →
    y ∈ ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet →
    y ∉ ((repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).state E).pendingSet →
    ω ∈ Fail ⟨k, Nat.lt_of_succ_le hk⟩ y

/-! ## 2. Unrestricted ⇒ restricted -/

section ToRun

variable {P : ScaleParams} {H : HorizonConfig P} (S0 : Stage0StartData P H)
  {I : RepairedStageReplayInputs P H}

theorem SweepGuardProvenance.toRun {g : ℕ → ℝ} (h : SweepGuardProvenance P H I g) :
    RunSweepGuardProvenance P H S0 I g :=
  fun ω k hk E y hE hnc hy => h ω ⟨k, Nat.lt_of_succ_le hk⟩ _ _ _ E y hE hnc hy

theorem CommitComponentProvenance.toRun {Rf D : ℕ → ℝ} (h : CommitComponentProvenance P H I Rf D) :
    RunCommitComponentProvenance P H S0 I Rf D :=
  fun ω k hk hclear E x hE hnc hx => h ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear _ E x hE hnc hx

theorem SweepInstallProvenance.toRun (h : SweepInstallProvenance P H I) :
    RunSweepInstallProvenance P H S0 I :=
  fun ω k hk E v hE hnc hv hv' => h ω ⟨k, Nat.lt_of_succ_le hk⟩ _ _ _ E v hE hnc hv hv'

theorem CommitInstallSpec.toRun {R4 : ℕ → ℝ} (h : CommitInstallSpec P H I R4) :
    RunCommitInstallSpec P H S0 I R4 :=
  fun ω k hk hclear E v hE hnc hv hv' => h ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear _ E v hE hnc hv hv'

theorem CommitNoNewPending.toRun (h : CommitNoNewPending I.cm) : RunCommitNoNewPending P H S0 I :=
  fun ω k hk hclear E => h ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear _ E

theorem CommitComponentSpec.toRun {Rf : ℕ → ℝ} {Rc : ℕ → ℕ} (h : CommitComponentSpec P H I Rf Rc) :
    RunCommitComponentSpec P H S0 I Rf Rc :=
  fun ω k hk hclear E x hE hnc hx => h ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear _ E x hE hnc hx

end ToRun

/-! ## 3. The commit on the run is given by commit data -/

/-- On the run's own inputs the commit operator is `commitOfData` for some `CommitStepData`
(only cuts and next states are compared). Nothing is asserted on other (non-buffered) inputs. -/
structure RunCommitData (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) where
  D : ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m),
    k + 1 ≤ H.J_clear →
      CommitStepData P H (fullOmegaTrueSign ω) k (runSweepOut P H S0 I ω k hk)
  cuts_eq : ∀ ω k hk hclear,
    (I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
      (runSweepOut P H S0 I ω k hk)).stageCuts = (D ω k hk hclear).stageCuts
  next_eq : ∀ ω k hk hclear,
    (I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
      (runSweepOut P H S0 I ω k hk)).nextState =
      (commitOfData (runSweepOut P H S0 I ω k hk) (D ω k hk hclear)).nextState

section Data

variable {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H}
  {I : RepairedStageReplayInputs P H}

lemma RunCommitData.pendingSet_eq (R : RunCommitData P H S0 I)
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m)
    (hclear : k + 1 ≤ H.J_clear) (E : ℝ) :
    ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
      (runSweepOut P H S0 I ω k hk)).nextState E).pendingSet =
      (((runSweepOut P H S0 I ω k hk).nextState E).pendingSet ∪
        ((R.D ω k hk hclear).failPending E ∩ ((runSweepOut P H S0 I ω k hk).nextState E).activeSet))
        \ (R.D ω k hk hclear).V_del E := by
  rw [R.next_eq ω k hk hclear, commitOfData_pendingSet]

lemma RunCommitData.terminalSet_eq (R : RunCommitData P H S0 I)
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m)
    (hclear : k + 1 ≤ H.J_clear) (E : ℝ) :
    ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
      (runSweepOut P H S0 I ω k hk)).nextState E).terminalSet =
      ((runSweepOut P H S0 I ω k hk).nextState E).terminalSet ∪ (R.D ω k hk hclear).V_del E := by
  rw [R.next_eq ω k hk hclear, commitOfData_nextState]
  exact StageTrans.applySimultaneousCommit_terminalSet _ _ _ _ _

/-- Run-restricted `CommitNoNewPending` from the data, when failed groups keep only pending
sites (`hF`). -/
theorem RunCommitData.noNewPending (R : RunCommitData P H S0 I)
    (hF : ∀ ω k hk hclear E, (R.D ω k hk hclear).failPending E ⊆
      ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet) :
    RunCommitNoNewPending P H S0 I := by
  intro ω k hk hclear E x hx
  rw [R.pendingSet_eq ω k hk hclear E] at hx
  obtain ⟨hx1, _⟩ := Finset.mem_sdiff.mp hx
  rcases Finset.mem_union.mp hx1 with h | h
  · exact h
  · exact hF ω k hk hclear E (Finset.mem_inter.mp h).1

/-- **Run-restricted `commitComponentSpec_of_data`.** -/
theorem RunCommitData.componentSpec (R : RunCommitData P H S0 I) {Rf : ℕ → ℝ} {Rc : ℕ → ℕ}
    (hF : ∀ ω k hk hclear E, (R.D ω k hk hclear).failPending E ⊆
      ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet)
    (hVspec : ∀ ω k hk hclear E x, E ∈ Set.Ioo P.u P.v →
      E ∉ ((R.D ω k hk hclear).stageCuts : Set ℝ) →
      x ∈ ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet →
      x ∉ (R.D ω k hk hclear).V_del E →
      (∃ y, (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ Rf (k + 1) ∧
        birthLeaf P H I ⟨k, Nat.lt_of_succ_le hk⟩ y ω) ∨
      Real.exp (Freedman.nuPar * H.zClock (k + 1)) <
        ((StageTrans.pendComp ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet
          (Rc (k + 1)) x).card : ℝ)) :
    RunCommitComponentSpec P H S0 I Rf Rc := by
  intro ω k hk hclear E x hE hnc hx
  have hxp := R.noNewPending hF ω k hk hclear E hx
  rw [R.pendingSet_eq ω k hk hclear E] at hx
  have hxV := (Finset.mem_sdiff.mp hx).2
  rw [R.cuts_eq ω k hk hclear] at hnc
  exact ⟨hxp, hVspec ω k hk hclear E x hE hnc hxp hxV⟩

/-- **Run-restricted `commitComponentProvenance_of_spec`.** -/
theorem RunCommitComponentSpec.toProvenance {Rf : ℕ → ℝ} {Rc : ℕ → ℕ}
    (hspec : RunCommitComponentSpec P H S0 I Rf Rc) :
    RunCommitComponentProvenance P H S0 I Rf
      (fun j => (Nat.floor (Real.exp (Freedman.nuPar * H.zClock j)) : ℝ) * (Rc j : ℝ)) := by
  intro ω k hk hclear E x hE hnc hx
  obtain ⟨hxpre, hcase⟩ := hspec ω k hk hclear E x hE hnc hx
  refine ⟨hxpre, ?_⟩
  rcases hcase with hleaf | hbig
  · exact Or.inl hleaf
  · right
    set N := Nat.floor (Real.exp (Freedman.nuPar * H.zClock (k + 1))) with hN
    have hlt : N < (StageTrans.pendComp ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet
        (Rc (k + 1)) x).card :=
      (Nat.floor_lt (Real.exp_pos _).le).mpr hbig
    obtain ⟨X, _, hXsub, hXcard, hXd⟩ :=
      explore_pendComp ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet (Rc (k + 1)) hxpre
        N (by omega)
    refine ⟨X, by omega, fun w hw => ⟨?_, StageTrans.pendComp_subset _ _ _ (hXsub hw)⟩⟩
    have h := hXd w hw
    show (ResetGeom.torusL1Dist H.L x w : ℝ) ≤ (N : ℝ) * (Rc (k + 1) : ℝ)
    exact_mod_cast h

/-- **Run-restricted `CommitInstallSpec` from the data**: every installed site `v ∈ V_del` that
was not already terminal has a post-sweep pending site within `R4`. -/
theorem RunCommitData.installSpec (R : RunCommitData P H S0 I) {R4 : ℕ → ℝ}
    (hInst : ∀ ω k hk hclear E v, E ∈ Set.Ioo P.u P.v →
      E ∉ ((R.D ω k hk hclear).stageCuts : Set ℝ) →
      v ∈ (R.D ω k hk hclear).V_del E →
      v ∉ ((runSweepOut P H S0 I ω k hk).nextState E).terminalSet →
      ∃ y' ∈ ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet,
        (ResetGeom.torusL1Dist H.L v y' : ℝ) ≤ R4 (k + 1)) :
    RunCommitInstallSpec P H S0 I R4 := by
  intro ω k hk hclear E v hE hnc hv hvnot
  rw [R.terminalSet_eq ω k hk hclear E] at hv
  rw [R.cuts_eq ω k hk hclear] at hnc
  rcases Finset.mem_union.mp hv with h | h
  · exact absurd h hvnot
  · exact hInst ω k hk hclear E v hE hnc h hvnot

/-- Run-restricted `runNewPendingEv_subset_fail`. -/
theorem runNewPendingEv_subset_fail_R
    (Fail : Fin H.m → Torus3D H.L → Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal))
    (hprov : RunSweepPendingProvenance P H S0 I Fail) (hcm : RunCommitNoNewPending P H S0 I)
    (s : Fin H.m) (y : Torus3D H.L) :
    runNewPendingEv P H S0 I s y ⊆ Fail s y := by
  intro ω hω
  obtain ⟨E, hE, hnc, hy, hy_prev⟩ := mem_runNewPendingEv.mp hω
  have hk : s.val + 1 ≤ H.m := s.isLt
  have hnc' : E ∉ ((runSweepOut P H S0 I ω s.val hk).stageCuts : Set ℝ) :=
    fun h => hnc (runSweepOut_cuts_sub ω s.val hk h)
  have hy' : y ∈ ((runSweepOut P H S0 I ω s.val hk).nextState E).pendingSet := by
    change y ∈ ((repairedStep P H I ω ⟨s.val, Nat.lt_of_succ_le hk⟩
      (repairedRun P H S0 I ω s.val (Nat.le_of_succ_le hk))).nextState E).pendingSet at hy
    unfold repairedStep at hy
    split_ifs at hy with h
    · exact hcm ω s.val hk h E hy
    · exact hy
  exact hprov ω s.val hk E y hE hnc' hy' hy_prev

end Data

/-! ## 4. The BFS, abort and terminal split from run-restricted provenance -/

variable {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H}
  {I : RepairedStageReplayInputs P H}

lemma run_succ_pending_sub_sweep_R {Rf D : ℕ → ℝ} (hP2 : RunCommitComponentProvenance P H S0 I Rf D)
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) {E : ℝ}
    (hE : E ∈ Set.Ioo P.u P.v) (hnc : E ∉ ((repairedRun P H S0 I ω (k + 1) hk).cuts : Set ℝ))
    {x : Torus3D H.L} (hx : x ∈ ((repairedRun P H S0 I ω (k + 1) hk).state E).pendingSet) :
    x ∈ ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet := by
  change E ∉ ((repairedStep P H I ω ⟨k, Nat.lt_of_succ_le hk⟩
    (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk))).stageCuts : Set ℝ) at hnc
  change x ∈ ((repairedStep P H I ω ⟨k, Nat.lt_of_succ_le hk⟩
    (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk))).nextState E).pendingSet at hx
  unfold repairedStep at hnc hx
  split_ifs at hnc hx with h
  · exact (hP2 ω k hk h E x hE hnc hx).1
  · exact hx


/-- **Tracing lemma.** A pending site at stage `k ≥ r` traces back to a birth leaf at a stage in
`(r, k]` or to a pending site at stage `r`, within the accumulated guard radius. -/
theorem run_pending_trace_R {g Rf D : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i)
    (hP1 : RunSweepGuardProvenance P H S0 I g) (hP2 : RunCommitComponentProvenance P H S0 I Rf D)
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v)
    (r : ℕ) (hr : r ≤ H.m) :
    ∀ k, r ≤ k → ∀ hk : k ≤ H.m, E ∉ ((repairedRun P H S0 I ω k hk).cuts : Set ℝ) →
      ∀ y ∈ ((repairedRun P H S0 I ω k hk).state E).pendingSet,
        (∃ (s : Fin H.m) (y'' : Torus3D H.L), r < s.val + 1 ∧ s.val + 1 ≤ k ∧
          (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤ ∑ i ∈ Finset.Ioc r k, g i ∧
          birthLeaf P H I s y'' ω) ∨
        (∃ a ∈ ((repairedRun P H S0 I ω r hr).state E).pendingSet,
          (ResetGeom.torusL1Dist H.L y a : ℝ) ≤ ∑ i ∈ Finset.Ioc r k, g i) := by
  intro k hrk
  induction k, hrk using Nat.le_induction with
  | base =>
    intro _ _ y hy
    right
    exact ⟨y, hy, by simp [ResetGeom.torusL1Dist_self]⟩
  | succ k hrk ih =>
    intro hk hnc y hy
    have hy' := run_succ_pending_sub_sweep_R hP2 ω k hk hE hnc hy
    have hnc' : E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ) :=
      fun h => hnc (runSweepOut_cuts_sub ω k hk h)
    have hsum : ∑ i ∈ Finset.Ioc r (k + 1), g i = ∑ i ∈ Finset.Ioc r k, g i + g (k + 1) :=
      Finset.sum_Ioc_succ_top hrk g
    have hS0 : 0 ≤ ∑ i ∈ Finset.Ioc r k, g i := Finset.sum_nonneg fun i _ => hg i
    rcases hP1 ω k hk E y hE hnc' hy' with
      ⟨y', hy'mem, hdy⟩ | ⟨y'', hdy, hleaf⟩
    · have hnck : E ∉ ((repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).cuts : Set ℝ) :=
        fun h => hnc (repairedRun_cuts_succ P H S0 I ω k hk h)
      rcases ih (Nat.le_of_succ_le hk) hnck y' hy'mem with
        ⟨s, y'', h1, h2, h3, h4⟩ | ⟨a, ha, h3⟩
      · left
        refine ⟨s, y'', h1, by omega, ?_, h4⟩
        have ht : (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤
            ResetGeom.torusL1Dist H.L y y' + ResetGeom.torusL1Dist H.L y' y'' := by
          exact_mod_cast ResetGeom.torusL1Dist_triangle H.L y y' y''
        rw [hsum]; linarith
      · right
        refine ⟨a, ha, ?_⟩
        have ht : (ResetGeom.torusL1Dist H.L y a : ℝ) ≤
            ResetGeom.torusL1Dist H.L y y' + ResetGeom.torusL1Dist H.L y' a := by
          exact_mod_cast ResetGeom.torusL1Dist_triangle H.L y y' a
        rw [hsum]; linarith
    · left
      refine ⟨⟨k, Nat.lt_of_succ_le hk⟩, y'', by simp only; omega, le_rfl, ?_, hleaf⟩
      rw [hsum]; linarith

/-- Post-sweep form of the tracing lemma (one sweep step, then `run_pending_trace_R`). -/
theorem sweep_pending_trace_R {g Rf D : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i)
    (hP1 : RunSweepGuardProvenance P H S0 I g) (hP2 : RunCommitComponentProvenance P H S0 I Rf D)
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v)
    (r : ℕ) (hr : r ≤ H.m) (k : ℕ) (hrk : r ≤ k) (hk : k + 1 ≤ H.m)
    (hnc : E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ))
    {w : Torus3D H.L} (hw : w ∈ ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet) :
    (∃ (s : Fin H.m) (y'' : Torus3D H.L), r < s.val + 1 ∧ s.val + 1 ≤ k + 1 ∧
      (ResetGeom.torusL1Dist H.L w y'' : ℝ) ≤ ∑ i ∈ Finset.Ioc r (k + 1), g i ∧
      birthLeaf P H I s y'' ω) ∨
    (∃ a ∈ ((repairedRun P H S0 I ω r hr).state E).pendingSet,
      (ResetGeom.torusL1Dist H.L w a : ℝ) ≤ ∑ i ∈ Finset.Ioc r (k + 1), g i) := by
  have hsum : ∑ i ∈ Finset.Ioc r (k + 1), g i = ∑ i ∈ Finset.Ioc r k, g i + g (k + 1) :=
    Finset.sum_Ioc_succ_top hrk g
  have hS0 : 0 ≤ ∑ i ∈ Finset.Ioc r k, g i := Finset.sum_nonneg fun i _ => hg i
  rcases hP1 ω k hk E w hE hnc hw with
    ⟨y', hy'mem, hdy⟩ | ⟨y'', hdy, hleaf⟩
  · have hnck : E ∉ ((repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).cuts : Set ℝ) :=
      fun h => hnc (run_cuts_sub_sweep ω k hk h)
    rcases run_pending_trace_R hg hP1 hP2 ω hE r hr k hrk (Nat.le_of_succ_le hk) hnck y' hy'mem with
      ⟨s, y'', h1, h2, h3, h4⟩ | ⟨a, ha, h3⟩
    · left
      refine ⟨s, y'', h1, by omega, ?_, h4⟩
      have ht : (ResetGeom.torusL1Dist H.L w y'' : ℝ) ≤
          ResetGeom.torusL1Dist H.L w y' + ResetGeom.torusL1Dist H.L y' y'' := by
        exact_mod_cast ResetGeom.torusL1Dist_triangle H.L w y' y''
      rw [hsum]; linarith
    · right
      refine ⟨a, ha, ?_⟩
      have ht : (ResetGeom.torusL1Dist H.L w a : ℝ) ≤
          ResetGeom.torusL1Dist H.L w y' + ResetGeom.torusL1Dist H.L y' a := by
        exact_mod_cast ResetGeom.torusL1Dist_triangle H.L w y' a
      rw [hsum]; linarith
  · left
    refine ⟨⟨k, Nat.lt_of_succ_le hk⟩, y'', by simp only; omega, le_rfl, ?_, hleaf⟩
    rw [hsum]; linarith





/-- **Pending-ancestry BFS for the run** (the `pending_ancestry_bfs` field of
`RunGeometryContract` with `stagePendingEv := runPendingEv`), from guard/commit provenance and
four numerical inequalities. -/
theorem run_pending_ancestry_bfs_R (P : ScaleParams) (H : HorizonConfig P)
    (S0 : Stage0StartData P H) (I : RepairedStageReplayInputs P H)
    {g Rf D : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i)
    (hP1 : RunSweepGuardProvenance P H S0 I g) (hP2 : RunCommitComponentProvenance P H S0 I Rf D)
    {C_exp C_guard : ℝ}
    (hN1 : ∀ j, 1 ≤ j → j ≤ H.J_clear →
      ∑ i ∈ Finset.Ioc 0 j, g i ≤ C_guard * Real.exp (Freedman.uPar * H.zClock j))
    (hN2 : ∀ j, 1 ≤ j → j ≤ H.J_clear →
      D j + ∑ i ∈ Finset.Ioc 0 j, g i ≤ (H.clock j) ^ (-Freedman.K0Par) / 2)
    (hN3 : ∀ j, 1 ≤ j → j ≤ H.J_clear →
      D j ≤ C_exp * Real.exp ((8 + Freedman.nuPar) * H.zClock j))
    (hN4 : ∀ j, 1 ≤ j → j ≤ H.J_clear → Rf j ≤ (H.clock j) ^ (-Freedman.K0Par) / 2) :
    ∀ {j r : ℕ}, 1 ≤ j → j ≤ H.J_clear → r < j →
    ∀ (x : Torus3D H.L) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal),
    ω ∈ runPendingEv P H S0 I j x →
    (∃ (s : Fin H.m) (y : Torus3D H.L),
      r < s.val + 1 ∧ s.val + 1 ≤ j ∧
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock j) ^ (-Freedman.K0Par) / 2 ∧
      (ω ∈ I.sw.ordNumFail s y ∨ ω ∈ I.ht.heatNumFail s y ∨
        ((H.clock (s.val + 1)) ^ Freedman.aPar < H.lam ∧
          fullOmegaFlips ω ∈ spatialCountAlarmFlipEvent H.L H.m (s.val + 1)
            (Nat.ceil (I.sw.C_chi * (H.clock (s.val + 1)) ^ (-Freedman.chiPar))) y))) ∨
    (1 ≤ r ∧ ∃ (E_exp : Finset (Torus3D H.L)) (anc : Torus3D H.L → Torus3D H.L),
      1 + Nat.floor (Real.exp (Freedman.nuPar * H.zClock j)) ≤ E_exp.card ∧
      (∀ w ∈ E_exp, (ResetGeom.torusL1Dist H.L x w : ℝ) ≤
        C_exp * Real.exp ((8 + Freedman.nuPar) * H.zClock j)) ∧
      (∀ w ∈ E_exp, (ResetGeom.torusL1Dist H.L w (anc w) : ℝ) ≤
        C_guard * Real.exp (Freedman.uPar * H.zClock j) ∧
        ω ∈ runPendingEv P H S0 I r (anc w))) := by
  intro j r hj1 hjJ hrj x ω hω
  have hJm := StageTrans.J_clear_lt_m P H
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hk : k + 1 ≤ H.m := by omega
  have hrk : r ≤ k := by omega
  have hr : r ≤ H.m := by omega
  obtain ⟨E, hE, hnc0, hx0⟩ := (mem_runPendingEv hk).mp hω
  have hclear : (⟨k, Nat.lt_of_succ_le hk⟩ : Fin H.m).val + 1 ≤ H.J_clear := hjJ
  have hstep : repairedStep P H I ω ⟨k, Nat.lt_of_succ_le hk⟩
      (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)) =
      I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear (runSweepOut P H S0 I ω k hk) := by
    unfold repairedStep
    exact dite_eq_left hclear
  have hnc : E ∉ ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
      (runSweepOut P H S0 I ω k hk)).stageCuts : Set ℝ) := by
    rw [← hstep]; exact hnc0
  have hx : x ∈ ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
      (runSweepOut P H S0 I ω k hk)).nextState E).pendingSet := by
    rw [← hstep]; exact hx0
  obtain ⟨_, hcase⟩ := hP2 ω k hk hclear E x hE hnc hx
  have hnc_sw : E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ) :=
    fun h => hnc (I.cm.commitCuts_mono _ _ _ _ h)
  have hsub : ∑ i ∈ Finset.Ioc r (k + 1), g i ≤ ∑ i ∈ Finset.Ioc 0 (k + 1), g i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_left (Nat.zero_le r))
      (fun i _ _ => hg i)
  rcases hcase with ⟨y, hdy, hleaf⟩ | ⟨X, hXcard, hX⟩
  · left
    exact ⟨⟨k, Nat.lt_of_succ_le hk⟩, y, by simp only; omega, le_rfl,
      hdy.trans (hN4 _ hj1 hjJ), hleaf⟩
  · by_cases hall : ∀ w ∈ X, ∃ a ∈ ((repairedRun P H S0 I ω r hr).state E).pendingSet,
        (ResetGeom.torusL1Dist H.L w a : ℝ) ≤ ∑ i ∈ Finset.Ioc r (k + 1), g i
    · rcases Nat.eq_zero_or_pos r with hr0 | hr0
      · exfalso
        have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨w, hw⟩ := hXne
        obtain ⟨a, ha, _⟩ := hall w hw
        subst hr0
        rw [run_zero_pending_empty ω hr E] at ha
        exact Finset.notMem_empty a ha
      · right
        classical
        refine ⟨hr0, X, fun w => if hw : w ∈ X then Classical.choose (hall w hw) else w,
          hXcard, fun w hw => (hX w hw).1.trans (hN3 _ hj1 hjJ), fun w hw => ?_⟩
        have hspec := Classical.choose_spec (hall w hw)
        simp only [hw, ↓reduceDIte]
        refine ⟨hspec.2.trans (hsub.trans (le_trans (by linarith [hN2 _ hj1 hjJ,
          (hN1 _ hj1 hjJ)]) (hN1 _ hj1 hjJ))), ?_⟩
        refine (mem_runPendingEv hr).mpr ⟨E, hE, fun h => hnc0 ?_, hspec.1⟩
        exact run_cuts_mono ω r hr (k + 1) (by omega) hk h
    · obtain ⟨w, hwX, hw⟩ : ∃ w ∈ X, ¬ ∃ a ∈ ((repairedRun P H S0 I ω r hr).state E).pendingSet,
          (ResetGeom.torusL1Dist H.L w a : ℝ) ≤ ∑ i ∈ Finset.Ioc r (k + 1), g i := by
        by_contra hcon
        exact hall fun w hw => by_contra fun h => hcon ⟨w, hw, h⟩
      rcases sweep_pending_trace_R hg hP1 hP2 ω hE r hr k hrk hk hnc_sw (hX w hwX).2 with
        ⟨s, y'', h1, h2, h3, h4⟩ | hanc
      · left
        refine ⟨s, y'', h1, h2, ?_, h4⟩
        have ht : (ResetGeom.torusL1Dist H.L x y'' : ℝ) ≤
            ResetGeom.torusL1Dist H.L x w + ResetGeom.torusL1Dist H.L w y'' := by
          exact_mod_cast ResetGeom.torusL1Dist_triangle H.L x w y''
        have hxw := (hX w hwX).1
        linarith [hN2 _ hj1 hjJ]
      · exact absurd hanc hw

/-- A pending site appearing from a clean state has a birth leaf within the guard radius. -/
theorem runFreshPendingEv_birthLeaf_R {P : ScaleParams} {H : HorizonConfig P}
    {S0 : Stage0StartData P H} {I : RepairedStageReplayInputs P H} {g Rf D : ℕ → ℝ}
    (hP1 : RunSweepGuardProvenance P H S0 I g) (hP2 : RunCommitComponentProvenance P H S0 I Rf D)
    (s : Fin H.m) (y : Torus3D H.L) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal)
    (hω : ω ∈ runFreshPendingEv P H S0 I s y) :
    ∃ y'', (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤ g (s.val + 1) ∧ birthLeaf P H I s y'' ω := by
  obtain ⟨E, hE, hnc, hy, hempty⟩ := mem_runFreshPendingEv.mp hω
  have hk : s.val + 1 ≤ H.m := s.isLt
  have hy' := run_succ_pending_sub_sweep_R hP2 ω s.val hk hE hnc hy
  have hnc' : E ∉ ((runSweepOut P H S0 I ω s.val hk).stageCuts : Set ℝ) :=
    fun h => hnc (runSweepOut_cuts_sub ω s.val hk h)
  rcases hP1 ω s.val hk E y hE hnc' hy' with
    ⟨y', hy'mem, _⟩ | hleaf
  · exfalso
    have hmem : y' ∈ ((repairedRun P H S0 I ω s.val s.isLt.le).state E).pendingSet := hy'mem
    rw [hempty] at hmem
    exact Finset.notMem_empty y' hmem
  · exact hleaf

/-- **Assembly of the run-tied geometry contract.** -/
def RunGeometryContract.ofProvenance_R (P : ScaleParams) (H : HorizonConfig P)
    (S0 : Stage0StartData P H) (I : RepairedStageReplayInputs P H)
    {g Rf D : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i)
    (hP1 : RunSweepGuardProvenance P H S0 I g) (hP2 : RunCommitComponentProvenance P H S0 I Rf D)
    (C_exp C_guard C_clr_rad c_ord_cut c_clr_cut : ℝ)
    (hCexp_ge1 : 1 ≤ C_exp) (hCguard_ge1 : 1 ≤ C_guard) (hCclr_ge1 : 1 ≤ C_clr_rad)
    (hc_ord_pos : 0 < c_ord_cut) (hc_clr_pos : 0 < c_clr_cut)
    (hN1 : ∀ j, 1 ≤ j → j ≤ H.J_clear →
      ∑ i ∈ Finset.Ioc 0 j, g i ≤ C_guard * Real.exp (Freedman.uPar * H.zClock j))
    (hN2 : ∀ j, 1 ≤ j → j ≤ H.J_clear →
      D j + ∑ i ∈ Finset.Ioc 0 j, g i ≤ (H.clock j) ^ (-Freedman.K0Par) / 2)
    (hN3 : ∀ j, 1 ≤ j → j ≤ H.J_clear →
      D j ≤ C_exp * Real.exp ((8 + Freedman.nuPar) * H.zClock j))
    (hN4 : ∀ j, 1 ≤ j → j ≤ H.J_clear → Rf j ≤ (H.clock j) ^ (-Freedman.K0Par) / 2)
    (postCutoffAbort : Fin H.m → Torus3D H.L → Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal))
    (hleaf_abort : ∀ (s : Fin H.m) (y : Torus3D H.L) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal),
      H.J_clear ≤ s.val → birthLeaf P H I s y ω → ω ∈ postCutoffAbort s y)
    (hcover : ∀ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val →
      ∃ (α : Type) (_ : Fintype α) (A_all A_feas : Finset α)
        (C Fail : α → Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal)),
        A_feas ⊆ A_all ∧
        (∀ ω, (A_all.filter fun a => ω ∈ C a).card ≤
          Replay.cellCount (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds
            (.prelimReset s y)).biUnion (I.sw.dagCuts ω))) ∧
        (∀ a ∈ A_feas,
          (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv).eventProb
              (Fail a) ≤
            Real.exp (-I.sw.c_tile_fail * (H.clock (s.val + 1)) ^ (-I.sw.γ_tile_fail)) *
              (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv).eventProb
                (C a)) ∧
        postCutoffAbort s y ⊆ A_feas.biUnion Fail ∪
          (if (H.clock (s.val + 1)) ^ Freedman.aPar < H.lam then
            liftFlipEvent (spatialCountAlarmFlipEvent H.L H.m (s.val + 1)
              (Nat.ceil (I.sw.C_chi * (H.clock (s.val + 1)) ^ (-Freedman.chiPar))) y)
          else ∅))
    (hsplit :
      ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal),
        (∀ x : Torus3D H.L, ω ∉ runPendingEv P H S0 I H.J_clear x) →
        (∀ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val → ω ∉ postCutoffAbort s y) →
        ∀ (n k₁ k₂ : ℕ), 1 ≤ n →
          (∀ j, j < k₁ → (c_ord_cut / (n : ℝ)) ^ (1 / (3 * Freedman.uPar)) < H.clock j) →
          (∀ j, j < k₂ → (c_clr_cut / (n : ℝ)) ^ (1 / (1 + Freedman.ehPar)) < H.clock j) →
          ∀ E ∈ Set.Ioo P.u P.v, E ∉ (repairedFinalCuts P H S0 I ω : Set ℝ) →
            ∃ T_ret T_omit : Finset (Torus3D H.L),
              (repairedFinalState P H S0 I ω E).terminalSet ⊆ T_ret ∪ T_omit ∧
              (∀ x₀ y : Torus3D H.L,
                (ResetGeom.torusL1Dist H.L x₀ y : ℝ) / 2 - (n : ℝ) / 4 ≤
                  ResetGeom.collapsedDist H.L T_ret x₀ y) ∧
              (∀ v ∈ T_omit,
                (∃ j ∈ Finset.Ico k₁ (H.m + 1),
                  1 ≤ j ∧ (H.clock j) ^ Freedman.aPar < H.lam ∧
                  fullOmegaFlips ω ∈ ordInstallFlipEvent H.L H.m j
                    (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v) ∨
                (∃ j ∈ Finset.Ico k₂ (H.J_clear + 1), 1 ≤ j ∧
                  (∃ y : Torus3D H.L,
                    (ResetGeom.torusL1Dist H.L v y : ℝ) ≤ C_clr_rad * (H.clock j) ^ (-4 : ℝ) ∧
                    (ω ∈ runPendingEv P H S0 I (j - 1) y ∨
                      ∃ (s : Fin H.m), s.val + 1 = j ∧
                        (ω ∈ I.sw.ordNumFail s y ∨ ω ∈ I.ht.heatNumFail s y ∨
                          ((H.clock j) ^ Freedman.aPar < H.lam ∧
                            fullOmegaFlips ω ∈ spatialCountAlarmFlipEvent H.L H.m j
                              (Nat.ceil (I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar))) y))))))) :
    RunGeometryContract P H S0 I where
  C_exp := C_exp
  hCexp_ge1 := hCexp_ge1
  C_guard := C_guard
  hCguard_ge1 := hCguard_ge1
  C_clr_rad := C_clr_rad
  hCclr_ge1 := hCclr_ge1
  c_ord_cut := c_ord_cut
  hc_ord_pos := hc_ord_pos
  c_clr_cut := c_clr_cut
  hc_clr_pos := hc_clr_pos
  stagePendingEv := runPendingEv P H S0 I
  stagePendingEv_zero := runPendingEv_zero P H S0 I
  runPending_sub := fun _ _ _ => subset_refl _
  pending_ancestry_bfs := run_pending_ancestry_bfs_R P H S0 I hg hP1 hP2 hN1 hN2 hN3 hN4
  postCutoffAbort := postCutoffAbort
  newPending_sub_abort := fun s y ω hs hω => by
    obtain ⟨y'', _, hleaf⟩ := runFreshPendingEv_birthLeaf_R hP1 hP2 s y ω hω
    exact ⟨y'', hleaf_abort s y'' ω hs hleaf⟩
  postCutoffAbort_cover := hcover
  terminal_split := hsplit

/-- **Terminal split for the run**, from installation provenance, guard provenance and the
retained-metric input. -/
theorem terminal_split_of_provenance_R {g R4 : ℕ → ℝ} {C_clr_rad c_ord_cut c_clr_cut : ℝ}
    (hP1 : RunSweepGuardProvenance P H S0 I g)
    (hT1 : RunSweepInstallProvenance P H S0 I) (hT2 : RunCommitInstallSpec P H S0 I R4)
    (hN5 : ∀ j, 1 ≤ j → j ≤ H.J_clear → R4 j + g j ≤ C_clr_rad * (H.clock j) ^ (-4 : ℝ))
    (hmet : EarlyTerminalMetric P H S0 I c_ord_cut c_clr_cut)
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal)
    (hnoPend : ∀ x : Torus3D H.L, ω ∉ runPendingEv P H S0 I H.J_clear x)
    (n k₁ k₂ : ℕ) (hn : 1 ≤ n)
    (hk₁ : ∀ j, j < k₁ → (c_ord_cut / (n : ℝ)) ^ (1 / (3 * Freedman.uPar)) < H.clock j)
    (hk₂ : ∀ j, j < k₂ → (c_clr_cut / (n : ℝ)) ^ (1 / (1 + Freedman.ehPar)) < H.clock j)
    (E : ℝ) (hE : E ∈ Set.Ioo P.u P.v) (hnc : E ∉ (repairedFinalCuts P H S0 I ω : Set ℝ)) :
    ∃ T_ret T_omit : Finset (Torus3D H.L),
      (repairedFinalState P H S0 I ω E).terminalSet ⊆ T_ret ∪ T_omit ∧
      (∀ x₀ y : Torus3D H.L,
        (ResetGeom.torusL1Dist H.L x₀ y : ℝ) / 2 - (n : ℝ) / 4 ≤
          ResetGeom.collapsedDist H.L T_ret x₀ y) ∧
      (∀ v ∈ T_omit,
        (∃ j ∈ Finset.Ico k₁ (H.m + 1),
          1 ≤ j ∧ (H.clock j) ^ Freedman.aPar < H.lam ∧
          fullOmegaFlips ω ∈ ordInstallFlipEvent H.L H.m j
            (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v) ∨
        (∃ j ∈ Finset.Ico k₂ (H.J_clear + 1), 1 ≤ j ∧
          (∃ y : Torus3D H.L,
            (ResetGeom.torusL1Dist H.L v y : ℝ) ≤ C_clr_rad * (H.clock j) ^ (-4 : ℝ) ∧
            (ω ∈ runPendingEv P H S0 I (j - 1) y ∨
              ∃ (s : Fin H.m), s.val + 1 = j ∧
                (ω ∈ I.sw.ordNumFail s y ∨ ω ∈ I.ht.heatNumFail s y ∨
                  ((H.clock j) ^ Freedman.aPar < H.lam ∧
                    fullOmegaFlips ω ∈ spatialCountAlarmFlipEvent H.L H.m j
                      (Nat.ceil (I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar))) y)))))) := by
  classical
  refine ⟨retainedTerminals P H S0 I ω E k₁ k₂, omittedTerminals P H S0 I ω E k₁ k₂, ?_,
    hmet ω hnoPend n k₁ k₂ hn hk₁ hk₂ E hE hnc, ?_⟩
  · intro v hv
    by_cases hlate : lateOrdInstalled P H S0 I ω E k₁ v ∨ lateClrInstalled P H S0 I ω E k₂ v
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hlate⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hlate⟩)
  · intro v hv
    obtain ⟨_, hlate⟩ := Finset.mem_filter.mp hv
    rcases hlate with ⟨k, hk, hk1, hvnot, hvin⟩ | ⟨k, hk, hk2, hkJ, hvnot, hvin⟩
    · -- ordinary late installation
      left
      have hnck1 : E ∉ ((repairedRun P H S0 I ω (k + 1) hk).cuts : Set ℝ) :=
        fun h => hnc (final_cuts_sub (k + 1) hk h)
      have hnc_sw : E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ) :=
        fun h => hnck1 (runSweepOut_cuts_sub ω k hk h)
      obtain ⟨hlam, hflip⟩ := hT1 ω k hk E v hE hnc_sw hvin hvnot
      exact ⟨k + 1, Finset.mem_Ico.mpr ⟨hk1, by omega⟩, by omega, hlam, hflip⟩
    · -- clearing late installation
      right
      have hclear : (⟨k, Nat.lt_of_succ_le hk⟩ : Fin H.m).val + 1 ≤ H.J_clear := hkJ
      have hstep : repairedStep P H I ω ⟨k, Nat.lt_of_succ_le hk⟩
          (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)) =
          I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear (runSweepOut P H S0 I ω k hk) := by
        unfold repairedStep
        exact dite_eq_left hclear
      have hnck1 : E ∉ ((repairedRun P H S0 I ω (k + 1) hk).cuts : Set ℝ) :=
        fun h => hnc (final_cuts_sub (k + 1) hk h)
      have hnc_cm : E ∉ ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
          (runSweepOut P H S0 I ω k hk)).stageCuts : Set ℝ) := by
        rw [← hstep]; exact hnck1
      have hvin' : v ∈ ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
          (runSweepOut P H S0 I ω k hk)).nextState E).terminalSet := by
        rw [← hstep]; exact hvin
      obtain ⟨y', hy'pend, hdy'⟩ := hT2 ω k hk hclear E v hE hnc_cm hvin' hvnot
      have hnc_sw : E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ) :=
        fun h => hnc_cm (I.cm.commitCuts_mono _ _ _ _ h)
      have hN := hN5 (k + 1) (by omega) hkJ
      refine ⟨k + 1, Finset.mem_Ico.mpr ⟨hk2, by omega⟩, by omega, ?_⟩
      rcases hP1 ω k hk E y' hE hnc_sw hy'pend with
        ⟨y'', hy''pend, hdy''⟩ | ⟨y'', hdy'', hleaf⟩
      · refine ⟨y'', ?_, Or.inl ?_⟩
        · have ht : (ResetGeom.torusL1Dist H.L v y'' : ℝ) ≤
              ResetGeom.torusL1Dist H.L v y' + ResetGeom.torusL1Dist H.L y' y'' := by
            exact_mod_cast ResetGeom.torusL1Dist_triangle H.L v y' y''
          linarith
        · have hkm : k ≤ H.m := Nat.le_of_succ_le hk
          refine (mem_runPendingEv (j := k + 1 - 1) (by omega)).mpr ⟨E, hE, ?_, ?_⟩
          · intro h
            exact hnc (final_cuts_sub k hkm h)
          · exact hy''pend
      · refine ⟨y'', ?_, Or.inr ⟨⟨k, Nat.lt_of_succ_le hk⟩, rfl, hleaf⟩⟩
        have ht : (ResetGeom.torusL1Dist H.L v y'' : ℝ) ≤
            ResetGeom.torusL1Dist H.L v y' + ResetGeom.torusL1Dist H.L y' y'' := by
          exact_mod_cast ResetGeom.torusL1Dist_triangle H.L v y' y''
        linarith


/-- **Full assembly of the run-tied geometry contract** from: guard provenance (P1, Part A),
commit component provenance (P2), ordinary installation provenance (T1, Part A), the commit
installation rule (T2), the BFS/clearing-mark numerics (N1–N5), a post-cutoff abort event containing
all post-cutoff birth leaves together with its covering, and the retained-terminal metric. -/
def RunGeometryContract.ofProvenanceFull_R (P : ScaleParams) (H : HorizonConfig P)
    (S0 : Stage0StartData P H) (I : RepairedStageReplayInputs P H)
    {g Rf D R4 : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i)
    (hP1 : RunSweepGuardProvenance P H S0 I g) (hP2 : RunCommitComponentProvenance P H S0 I Rf D)
    (hT1 : RunSweepInstallProvenance P H S0 I) (hT2 : RunCommitInstallSpec P H S0 I R4)
    (C_exp C_guard C_clr_rad c_ord_cut c_clr_cut : ℝ)
    (hCexp_ge1 : 1 ≤ C_exp) (hCguard_ge1 : 1 ≤ C_guard) (hCclr_ge1 : 1 ≤ C_clr_rad)
    (hc_ord_pos : 0 < c_ord_cut) (hc_clr_pos : 0 < c_clr_cut)
    (hN1 : ∀ j, 1 ≤ j → j ≤ H.J_clear →
      ∑ i ∈ Finset.Ioc 0 j, g i ≤ C_guard * Real.exp (Freedman.uPar * H.zClock j))
    (hN2 : ∀ j, 1 ≤ j → j ≤ H.J_clear →
      D j + ∑ i ∈ Finset.Ioc 0 j, g i ≤ (H.clock j) ^ (-Freedman.K0Par) / 2)
    (hN3 : ∀ j, 1 ≤ j → j ≤ H.J_clear →
      D j ≤ C_exp * Real.exp ((8 + Freedman.nuPar) * H.zClock j))
    (hN4 : ∀ j, 1 ≤ j → j ≤ H.J_clear → Rf j ≤ (H.clock j) ^ (-Freedman.K0Par) / 2)
    (hN5 : ∀ j, 1 ≤ j → j ≤ H.J_clear → R4 j + g j ≤ C_clr_rad * (H.clock j) ^ (-4 : ℝ))
    (postCutoffAbort : Fin H.m → Torus3D H.L → Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal))
    (hleaf_abort : ∀ (s : Fin H.m) (y : Torus3D H.L) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal),
      H.J_clear ≤ s.val → birthLeaf P H I s y ω → ω ∈ postCutoffAbort s y)
    (hcover : ∀ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val →
      ∃ (α : Type) (_ : Fintype α) (A_all A_feas : Finset α)
        (C Fail : α → Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal)),
        A_feas ⊆ A_all ∧
        (∀ ω, (A_all.filter fun a => ω ∈ C a).card ≤
          Replay.cellCount (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds
            (.prelimReset s y)).biUnion (I.sw.dagCuts ω))) ∧
        (∀ a ∈ A_feas,
          (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv).eventProb
              (Fail a) ≤
            Real.exp (-I.sw.c_tile_fail * (H.clock (s.val + 1)) ^ (-I.sw.γ_tile_fail)) *
              (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv).eventProb
                (C a)) ∧
        postCutoffAbort s y ⊆ A_feas.biUnion Fail ∪
          (if (H.clock (s.val + 1)) ^ Freedman.aPar < H.lam then
            liftFlipEvent (spatialCountAlarmFlipEvent H.L H.m (s.val + 1)
              (Nat.ceil (I.sw.C_chi * (H.clock (s.val + 1)) ^ (-Freedman.chiPar))) y)
          else ∅))
    (hmet : EarlyTerminalMetric P H S0 I c_ord_cut c_clr_cut) :
    RunGeometryContract P H S0 I :=
  RunGeometryContract.ofProvenance_R P H S0 I hg hP1 hP2 C_exp C_guard C_clr_rad c_ord_cut c_clr_cut
    hCexp_ge1 hCguard_ge1 hCclr_ge1 hc_ord_pos hc_clr_pos hN1 hN2 hN3 hN4 postCutoffAbort
    hleaf_abort hcover
    (fun ω hnoPend _ n k₁ k₂ hn hk₁ hk₂ E hE hnc =>
      terminal_split_of_provenance_R hP1 hT1 hT2 hN5 hmet ω hnoPend n k₁ k₂ hn hk₁ hk₂ E hE hnc)

end

end Anderson3D.GapC
