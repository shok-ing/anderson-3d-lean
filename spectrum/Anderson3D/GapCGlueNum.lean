import Anderson3D.GapAExec2Stored
import Anderson3D.GapCGlueLoc

/-!
# Part C glue: numerical failures of the run are charged to `ordFail`

`ordNumFail s y` of the sweep contract may be chosen as `ordFail D s y` (`GapCGlueOrd`):

* `ordFail_supp_contract`, `ordFail_cyl_contract`: its support and cylinder clauses, word for word as in
  `SweepProbData`.
* `runNumFailCharged_of_ord`: if `ordNumFail` contains `ordFail`, `RunNumFailCharged` holds for a run
  which follows the stored decisions, carries the stored records and lists the node cuts.
-/

namespace Anderson3D.GapCGlue

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.Multiscale.MasterRepair3
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapC Anderson3D.GapLoc
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. The clauses of the contract -/

section Contract

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  {F : SeedFam P_priv I pSite} {A_pass : ℝ} {signOf : GlobalStageState H.L → Torus3D H.L → Bool}
  {D : RunLoc fun s : Fin H.m => sched F A_pass signOf s}

/-- **Clause `ordNumFail_supp`** for `ordFail`. -/
theorem ordFail_supp_contract {M : ℕ} {ρ : Fin H.m → LayerRad} (hG : RunGeom pSite D M ρ)
    (hD : RunLocOK D P.u P.v)
    (hR : ∀ s : Fin H.m, runRad M ρ s.val + (ρ s).sw * M ≤ (H.clock (s.val + 1)) ^ (-11 : ℝ))
    (s : Fin H.m) (y : Torus3D H.L) :
    ResetGeom.dependsOnlyOn
      (fullSpatialSupport (m := H.m) pSite
        (Finset.univ.filter fun u : Torus3D H.L =>
          (ResetGeom.torusL1Dist H.L y u : ℝ) ≤ (H.clock (s.val + 1)) ^ (-11 : ℝ)))
      (ordFail D s y) := ordFail_supp hG hD s y (hR s)

/-- **Clause `ordNumFail_cyl`** for `ordFail`: the cuts of the anchor of a tile are among the output cuts
of the predecessors of the node of `y`, and `TrialFailBound` holds with the bound of the contract. -/
theorem ordFail_cyl_contract (hD : RunLocOK D P.u P.v)
    (hη : ∀ s ω, (D.clear s).η ω = fullOmegaTrueSign ω)
    {e1 e2 : ResetFun H} {S0 : ℝ → GlobalStageState H.L}
    {bad : FullOmega H.L H.m PrivCoord PrivVal → Finset ℝ}
    (h0 : ∀ ω, ∀ E ∈ Set.Ioo P.u P.v, E ∉ bad ω →
      HasRec (S0 E) fun x => ⟨eraseExact (D.r0 E x), 1, false⟩)
    (hsnd : ExSound D e1 e2 S0 bad) {c γ : ℝ}
    (hb : TrialFailBound D e1 e2 S0 bad fun s => Real.exp (-c * (H.clock (s.val + 1)) ^ (-γ)))
    {dagCuts : FullOmega H.L H.m PrivCoord PrivVal → ReplayNode H.L P.Nc H.m → Finset ℝ}
    (hcut : ∀ ω (s : Fin H.m) (y : Torus3D H.L), runTileCuts D ω s ((I.grid s).tileOf y) ⊆
      ((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds (.prelimReset s y)).biUnion (dagCuts ω))
    (s : Fin H.m) (y : Torus3D H.L) :
    ∃ (α : Type) (_ : Fintype α) (A : Finset α)
      (C Fail : α → Finset (FullOmega H.L H.m PrivCoord PrivVal)),
      (∀ ω, (A.filter fun a => ω ∈ C a).card =
        Replay.cellCount (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds
          (.prelimReset s y)).biUnion (dagCuts ω))) ∧
      (∀ a ∈ A, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (Fail a) ≤
        Real.exp (-c * (H.clock (s.val + 1)) ^ (-γ)) *
          (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (C a)) ∧
      ordFail D s y ⊆ A.biUnion Fail :=
  ordFail_cyl hD hη h0 hsnd hb s (Real.exp_pos _).le y _ fun ω =>
    Nat.succ_le_succ (Finset.card_le_card (hcut ω s y))

end Contract

/-! ## 2. The charge on the run -/

section Mid

variable {PrivCoord : Type} {PrivVal : PrivCoord → Type}
  {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}

/-- The cuts of the anchor of a tile are among the node cuts after the first reset. -/
lemma tileCuts_sub_mid {D : RunLoc sch} (hD : RunLocOK D P.u P.v)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (p : Pr H) (k : Fin (sch s).nT) :
    tileCuts (D.sweep s) P.u P.v ω p k ⊆ (midPair D P.u P.v ω s p).1 ((D.sweep s).anc k) := by
  have hj : (sch s).order.idxOf k < (sch s).order.length :=
    List.idxOf_lt_length_iff.2 ((hD.valid s).order_mem k)
  refine Finset.Subset.trans ?_ (sweep_cuts_sub_mid hD ω s p _)
  refine Finset.Subset.trans ?_ (sweepPre_cuts_mono (hD.sweep s) P.u P.v ω p hj le_rfl _)
  rw [sweepPre_succ (D.sweep s) P.u P.v ω p _ hj, List.getElem_idxOf hj]
  exact ancCuts_sub_step k ω _ _

end Mid

section Run

variable {S0 : Stage0StartData P H} {J : RepairedStageReplayInputs P H}
  {I : SchedInp P H} {F : SeedFam J.P_priv I J.privSite} {A_pass : ℝ}
  {signOf : GlobalStageState H.L → Torus3D H.L → Bool}
  {dec : FullOmega H.L H.m J.PrivCoord J.PrivVal → (s : Fin H.m) → (ℝ → GlobalStageState H.L) →
    ℝ → ∀ k, TileDecision (runSched F A_pass signOf s) k}
  {D : RunLoc fun s : Fin H.m => sched F A_pass signOf s}

/-- **The charge of numerical failures**, if `ordNumFail` contains `ordFail`. -/
theorem runNumFailCharged_of_ord (hD : RunLocOK D P.u P.v)
    (hdec : ∀ ω s st E, dec ω s st E = sweepDec (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) E)
    (hrec : ∀ ω (s : Fin H.m), ∀ E ∈ Set.Ioo P.u P.v,
      E ∉ ((runSweepOut P H S0 J ω s.val s.isLt).stageCuts : Set ℝ) →
      HasRec ((repairedRun P H S0 J ω s.val s.isLt.le).state E) ((runPair D P.u P.v ω s.val).2 E))
    (hcut : ∀ ω (s : Fin H.m) x, (midPair D P.u P.v ω s (runPair D P.u P.v ω s.val)).1 x ⊆
      (runSweepOut P H S0 J ω s.val s.isLt).stageCuts)
    (h : ∀ s y, ordFail D s y ⊆ J.sw.ordNumFail s y) :
    RunNumFailCharged F A_pass signOf dec S0 := by
  classical
  intro ω n hn E hE hnc
  set s : Fin H.m := ⟨n, Nat.lt_of_succ_le hn⟩ with hs
  have hV := hD.valid s
  have hr := hrec ω s E hE hnc
  rw [hdec ω s _ E]
  intro j hj hrej hal _
  set i : Fin (I.grid s).nT := (sched F A_pass signOf s).order[j]'hj with hi
  have hidx : (sched F A_pass signOf s).order.idxOf i = j := hV.order_nodup.idxOf_getElem j hj
  refine ⟨chargeSite I s i, chargeSite_mem_Qtest I s i false, h s _ ?_⟩
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, E, hE, ?_, ?_⟩
  · rw [tileOf_chargeSite]
  · rw [tileOf_chargeSite]
    exact fun hc => hnc (hcut ω s _ (tileCuts_sub_mid hD ω s _ i hc))
  · rw [tileOf_chargeSite]
    refine ⟨hrej, ?_⟩
    have h0 : StoredEq (sched F A_pass signOf s) (SweepAccM.init (sched F A_pass signOf s).nT
        ((repairedRun P H S0 J ω s.val s.isLt.le).state E)) ((runPair D P.u P.v ω s.val).2 E) :=
      ⟨hr, fun i _ => (runPair_clean (D := D) (u := P.u) (v := P.v) ω s.val E i).1.symm, fun i =>
        ⟨fun h' => Bool.noConfusion
          ((runPair_clean (D := D) (u := P.u) (v := P.v) ω s.val E i).2.symm.trans h'),
          fun h' => absurd h' (Finset.notMem_empty i)⟩⟩
    have h1 := storedEq_prefix hV.order_nodup (hD.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) E _ h0 j
      hj.le
    refine (alarm_stored (hD.sweep s) ?_).symm.trans hal
    have h2 : tilePre (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) i =
        sweepPre (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) j :=
      congrArg (sweepPre (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val)) hidx
    exact (congrArg (fun q : Pr H => StoredEq (sched F A_pass signOf s) _ (q.2 E)) h2).mpr h1

end Run

end

end Anderson3D.GapCGlue
