import Anderson3D.GapAExec2Stored

/-!
# Part A: the sweep execution of the stored run

`StoredIn`: the input for one stage of the execution along the stored run, for an
entering family which satisfies the buffered predicate and carries the stored records: soundness of
the decisions, possible retries, the stored precision and `SweepEndIn`.

* `stageMap_stored`: `StageMap` for the stored run from `StoredIn`.
* `storedB2`: its `SweepExecutionB2`.
* `runSound_stored`: `RunSound` of the run follows from the same input.
* `recQ_commit`: commit and second reset lead from `RecQm` to `RecQ` of the next boundary.
-/

namespace Anderson3D.GapA.Exec

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset
open Anderson3D.GapALegal Anderson3D.Buf0 Anderson3D.Multiscale Anderson3D.GapAReset2
open Anderson3D.GapCLegal Anderson3D.FullAssemblyRepaired3 Anderson3D.Stage0Discharge
open Anderson3D.GapA.Sched Anderson3D.GapCGlue Anderson3D.GapLoc Anderson3D.StageTrans
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular FamAuxPending FamCommit swOfF inputsOfF famRun)
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. The commit -/

/-- **Commit and second reset keep the records.** -/
theorem recQ_commit {PrivCoord : Type} {PrivVal : PrivCoord → Type}
    {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}
    {RL : RunLoc sch} (hD : RunLocOK RL P.u P.v) {ω : FullOmega H.L H.m PrivCoord PrivVal}
    (s : Fin H.m) (hs : s.val + 1 ≤ H.J_clear) {st st' : ℝ → GlobalStageState H.L}
    {cuts cuts' : Finset ℝ} (h : RecQm RL (s.val + 1) ω st cuts) (hsub : cuts ⊆ cuts')
    (hcut : ∀ x, (stagePair RL P.u P.v ω s (runPair RL P.u P.v ω s.val)).1 x ⊆ cuts')
    (hst : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts' : Set ℝ) → ∃ rE rS,
      st' E = updateActiveR (applySimultaneousCommit (st E) (RL.clear s).σ ((RL.clear s).η ω)
        (clearV RL P.u P.v ω s (runPair RL P.u P.v ω s.val) E)
        (clearF RL P.u P.v ω s (runPair RL P.u P.v ω s.val) E)) rE rS ∧
      ∀ i, rS i = mid2Val RL P.u P.v ω s (runPair RL P.u P.v ω s.val) E i.1) :
    RecQ RL (s.val + 1) ω st' cuts' := by
  unfold RecQ
  rw [runPair_succ RL P.u P.v ω s]
  refine ⟨fun E hE hn => ?_, hcut⟩
  obtain ⟨rE, rS, h1, h2⟩ := hst E hE hn
  rw [h1]
  exact stored_commit ω hD s hs _ E ((h s rfl).1 E hE fun h' => hn (hsub h')) rE rS h2

/-! ## 2. The stage -/

section Stored

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
  {I : SchedInp P H} {F : SeedFam P_priv I privSite} {A_pass : ℝ}

/-- **Inputs of one stage along the stored run**, off the new cuts. -/
structure StoredIn (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (K : ℝ)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (st_in : ℝ → GlobalStageState H.L)
    (prevCuts : Finset ℝ) (Ic : Incl P) (π : Par) (Sc : InstallScales)
    (M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D ε : ℝ) : Prop where
  /-- Soundness of the decisions at the exact states. -/
  sound : ∀ E ∈ Set.Ioo P.u P.v,
    E ∉ (execCutsM (storedExec RL (stdRad H K ·.val)) ω s st_in prevCuts : Set ℝ) →
    SoundPrefixes (sched F A_pass stageSign s) ω
      (sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E) (st_in E)
  /-- The retry of a rejected tile fails with probability below one. -/
  retry : ∀ E ∈ Set.Ioo P.u P.v,
    E ∉ (execCutsM (storedExec RL (stdRad H K ·.val)) ω s st_in prevCuts : Set ℝ) →
    let sc := sched F A_pass stageSign s
    let d := sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E
    ∀ j (hj : j < sc.order.length), (d sc.order[j]).accept = false →
      (OrdinaryTile.tileP (sc.retryCfg sc.order[j])).eventProb
        (trialFailM (sc.retryCfg sc.order[j])
          (rollbackM sc (prefixAccM sc ω d (st_in E) j) sc.order[j])
          (prefixAccM sc ω d (st_in E) j).mass
          (sc.signOf (rollbackM sc (prefixAccM sc ω d (st_in E) j) sc.order[j])) sc.A_pass) < 1
  /-- Precision of the stored reset. -/
  stored : ∀ E ∈ Set.Ioo P.u P.v,
    E ∉ (execCutsM (storedExec RL (stdRad H K ·.val)) ω s st_in prevCuts : Set ℝ) →
    ∀ i : {i // i ∈ (execSweepStateM (storedExec RL (stdRad H K ·.val)) ω s st_in E).activeSet},
      ‖mid1Val RL P.u P.v ω s (runPair RL P.u P.v ω s.val) E i.1 -
        (((execSweepStateM (storedExec RL (stdRad H K ·.val)) ω s st_in E).site i.1).rExact +
          execZM (storedExec RL (stdRad H K ·.val)) ω s st_in E i)‖ ≤ (H.clock (s + 1)) ^ (5000 : ℕ)
  /-- Output of the row sweep and of the installation geometry. -/
  sweepEnd : ∀ E ∈ Set.Ioo P.u P.v,
    E ∉ (execCutsM (storedExec RL (stdRad H K ·.val)) ω s st_in prevCuts : Set ℝ) →
    Nonempty (SweepEndIn P H Ic π Sc s (st_in E)
      (execSweepStateM (storedExec RL (stdRad H K ·.val)) ω s st_in E) M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D ε)

variable {RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s} {K : ℝ}

theorem schedOK_stored (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) :
    SchedOK (storedExec RL (stdRad H K ·.val)) ω s where
  valid := sched_valid F A_pass stageSign s
  casc := sched_casc F A_pass stageSign s
  rule := fun _ _ => rfl
  seed := seedReads_sched F A_pass stageSign s ω

/-- **`StageIn` of the stored run.** -/
theorem StoredIn.stageIn (hD : RunLocOK RL P.u P.v) {ω : FullOmega H.L H.m PrivCoord PrivVal}
    {s : Fin H.m} {st_in : ℝ → GlobalStageState H.L} {prevCuts : Finset ℝ} {Ic : Incl P} {π : Par}
    {Sc : InstallScales} {M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D ε : ℝ}
    (h : StoredIn RL K ω s st_in prevCuts Ic π Sc M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D ε) :
    StageIn (storedExec RL (stdRad H K ·.val)) ω s st_in prevCuts Ic π Sc M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀
      C_D ε where
  committed := fun E hE hn => committed_of_sound (schedOK_stored ω s) (h.sound E hE hn) (h.retry E hE hn)
  const := dataConst_storedExec hD ω s st_in prevCuts
  stored := h.stored
  sweepEnd := h.sweepEnd

end Stored

/-- Clauses of the buffered predicate for the stored run: records and a free clause. -/
abbrev recAnd {PrivCoord : Type} {PrivVal : PrivCoord → Type}
    {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}
    (RL : RunLoc sch) (Q : FamPred H PrivCoord PrivVal) : FamPred H PrivCoord PrivVal := (RecQ RL).and Q

/-- The same after the first reset. -/
abbrev recAndM {PrivCoord : Type} {PrivVal : PrivCoord → Type}
    {sch : (s : Fin H.m) → SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}
    (RL : RunLoc sch) (Q : FamPred H PrivCoord PrivVal) : FamPred H PrivCoord PrivVal := (RecQm RL).and Q

/-- **`StageMap` of the stored run.**  `Qf`, `Qfm` are free clauses. -/
theorem stageMap_stored
    (c_r c_A M_G C_A M_aux C_r ρ C_met c_ell Λ₀ C_ρ₀ κ_sw κ_mid ρ_sw ρ_mid C₁ C₁' : ℝ)
    (hcr : 0 < c_r) (hcA : 0 < c_A) (hMG : 0 ≤ M_G) (hCA : 0 ≤ C_A) (hMa : 0 ≤ M_aux) (hCr : 0 ≤ C_r)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hcell : 0 < c_ell) (hΛ₀ : 0 ≤ Λ₀) (hCρ₀ : 0 ≤ C_ρ₀)
    (hκ0 : 0 ≤ κ_sw) (hκ : κ_sw < κ_mid) (hρm : ρ_sw < ρ_mid) (hC₁ : 0 ≤ C₁) (hC₁' : C₁ < C₁') :
    ∃ C₀ K C_b C_D : ℝ, 1 ≤ C₀ ∧ 0 < K ∧ 1 ≤ C_b ∧ 0 ≤ C_D ∧
      ∀ (P : ScaleParams) (H : HorizonConfig P), c_r ≤ P.c_r → c_A ≤ P.c_A → P.C_A ≤ C_A →
        P.M_aux ≤ M_aux → P.C_r ≤ C_r → P.ρ_shift ≤ ρ → P.C_met ≤ C_met → c_ell ≤ P.c_ell →
        κ_mid ≤ kappaMid P.q → ρ_mid ≤ rhoMid P →
        ∀ (Ic : Incl P) (π : Par) (C_ord c_o α Cθ : ℝ) (PrivCoord : Type) [Fintype PrivCoord]
          [DecidableEq PrivCoord] (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)]
          [∀ c, DecidableEq (PrivVal c)] (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
          (privSite : PrivCoord → Torus3D H.L) (I : SchedInp P H) (F : SeedFam P_priv I privSite)
          (A_pass : ℝ) (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s)
          (Qf Qfm : FamPred H PrivCoord PrivVal),
          SigmaSmall P H π → (∀ s, AllRooms P H Ic π s (budget3 H α Cθ s)) → α ≤ rootExp →
          α ≤ 1 / 2 → C_b ≤ Cθ → 0 ≤ P.C_ell → 2 * P.C_ell ≤ Cθ * Real.sqrt P.q →
          RunLocOK RL P.u P.v →
          (∀ ω (s : Fin H.m) st_in prevCuts,
            bufC Ic π C_ord c_o (ExtraQ π (recAnd RL Qf)) s ω st_in prevCuts →
            StoredIn RL K ω s st_in prevCuts Ic π (stdScales H C_ord c_o) M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D
              (budget3 H α Cθ s) ∧
            Qfm (s + 1) ω (execNextM (storedExec RL (stdRad H K ·.val)) ω s st_in)
              (execCutsM (storedExec RL (stdRad H K ·.val)) ω s st_in prevCuts)) →
          StageMap Ic π C_ord c_o C₁' (recAnd RL Qf) (recAndM RL Qfm)
            (storedExec RL (stdRad H K ·.val)) := by
  obtain ⟨C₀, K, C_b, C_D, hC₀, hK, hCb, hCD, Hm⟩ := stageMap_of_inputs c_r c_A M_G C_A M_aux C_r ρ
    C_met c_ell Λ₀ C_ρ₀ κ_sw κ_mid ρ_sw ρ_mid C₁ C₁' hcr hcA hMG hCA hMa hCr hρ0 hρ1 hcell hΛ₀ hCρ₀
    hκ0 hκ hρm hC₁ hC₁'
  refine ⟨C₀, K, C_b, C_D, hC₀, hK, hCb, hCD, ?_⟩
  intro P H g1 g2 g3 g4 g5 g6 g7 g9 hκm hρm' Ic π C_ord c_o α Cθ PrivCoord _ _ PrivVal _ _ P_priv privSite
    I F A_pass RL Qf Qfm hS hR hα hα2 hCbθ hCe0 hCe hD hin
  refine Hm P H g1 g2 g3 g4 g5 g6 g7 g9 hκm hρm' Ic π C_ord c_o α Cθ PrivCoord PrivVal _ _ _ hS hR hα hα2
    hCbθ hCe0 hCe schedOK_stored (fun _ => rfl) fun ω s st_in prevCuts hb => ?_
  obtain ⟨h1, h2⟩ := hin ω s st_in prevCuts hb
  exact ⟨h1.stageIn hD, recQm_next hD hb.2.rest.1, h2⟩

/-! ## 3. The run -/

/-- **`RunSound` from soundness for buffered families**, for any two-level sweep execution. -/
theorem runSound_of_buf {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
    {I : SchedInp P H} (F : SeedFam P_priv I privSite) (A_pass : ℝ)
    (signOf : GlobalStageState H.L → Torus3D H.L → Bool) {KS : SweepConsts}
    {Buf BufMid : FamPred H PrivCoord PrivVal}
    (X : SweepExecutionB2 P H PrivCoord PrivVal P_priv privSite KS Buf BufMid)
    (CM : FamCommit P H PrivCoord PrivVal Buf BufMid) (S0 : Stage0StartData P H)
    (hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal, Buf 0 ω (initStageState P H S0) S0.initCuts)
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite
      (swOfF X.toSweepProbData X.toFamSweep CM S0 hbuf0))
    (dec : FullOmega H.L H.m PrivCoord PrivVal → (s : Fin H.m) → (ℝ → GlobalStageState H.L) → ℝ →
      ∀ k, TileDecision (sched F A_pass signOf s) k)
    (hs : ∀ ω (s : Fin H.m) st_in prevCuts hleg (hb : Buf s.val ω st_in prevCuts),
      ∀ E ∈ Set.Ioo P.u P.v, E ∉ (X.sweepCuts ω s st_in prevCuts hleg hb : Set ℝ) →
        SoundPrefixes (sched F A_pass signOf s) ω (dec ω s st_in E) (st_in E)) :
    RunSound (J := inputsOfF X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht) F A_pass signOf dec S0 := by
  intro ω k hk E hE hn
  rw [Multiscale.MasterRepair3.runSweepOut_eq_famRun X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht ω k
    hk] at hn
  rw [Multiscale.MasterRepair3.repairedRun_eq_famRun X.toSweepProbData X.toFamSweep CM S0 hbuf0 ht ω k
    (Nat.le_of_succ_le hk)]
  exact hs ω ⟨k, Nat.lt_of_succ_le hk⟩ _ _
    (famRun X.toFamSweep CM S0 hbuf0 ω k (Nat.le_of_succ_le hk)).legal
    (famRun X.toFamSweep CM S0 hbuf0 ω k (Nat.le_of_succ_le hk)).buf E hE hn

section Run

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
  {I : SchedInp P H} {F : SeedFam P_priv I privSite} {A_pass K : ℝ}
  {RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s}
  {Ic : Incl P} {π : Par} {C_ord c_o C₁ : ℝ} {Qf Qfm : FamPred H PrivCoord PrivVal} {KS : SweepConsts}
  (hD : RunLocOK RL P.u P.v)
  (hmap : StageMap Ic π C_ord c_o C₁ (recAnd RL Qf) (recAndM RL Qfm) (storedExec RL (stdRad H K ·.val)))
  (hC₁ : 0 < C₁) (hcl : H.clock 0 ≤ sharpClock P.q C₁)
  (hx : ∀ s : Fin H.m, ¬ s.val + 1 ≤ H.J_clear → ∀ ω st cuts, Qfm (s.val + 1) ω st cuts →
    Qf (s.val + 1) ω st cuts)
  (cellBound : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → ℕ)
  (G : SweepDagData P H P_priv privSite KS)

/-- **The two-level sweep execution of the stored run.** -/
abbrev storedB2 : SweepExecutionB2 P H PrivCoord PrivVal P_priv privSite KS
    (bufC Ic π C_ord c_o (ExtraQ π (recAnd RL Qf)))
    (bufMidC Ic π C_ord c_o (ExtraQm π C₁ (recAndM RL Qfm))) :=
  schedB2 (F := F) (A_pass := A_pass) (K := K)
    (dec := fun ω s _ E => sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E)
    (stored := (storedExec RL (stdRad H K ·.val)).stored)
    (extraCuts := (storedExec RL (stdRad H K ·.val)).extraCuts)
    (fun ω s st_in prevCuts _ => dataConst_storedExec (rad := (stdRad H K ·.val)) hD ω s st_in prevCuts)
    hmap hC₁ hcl
    (fun s hs ω st cuts h => ⟨recQ_of_noclear s hs ω st cuts h.1, hx s hs ω st cuts h.2⟩) cellBound G

variable
  (CM : FamCommit P H PrivCoord PrivVal (bufC Ic π C_ord c_o (ExtraQ π (recAnd RL Qf)))
    (bufMidC Ic π C_ord c_o (ExtraQm π C₁ (recAndM RL Qfm))))
  (S0 : Stage0StartData P H)
  (hbuf0 : ∀ ω : FullOmega H.L H.m PrivCoord PrivVal,
    bufC Ic π C_ord c_o (ExtraQ π (recAnd RL Qf)) 0 ω (initStageState P H S0) S0.initCuts)
  (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite
    (swOfF (storedB2 hD hmap hC₁ hcl hx cellBound G).toSweepProbData
      (storedB2 hD hmap hC₁ hcl hx cellBound G).toFamSweep CM S0 hbuf0))

/-- **`RunSound` of the run** from the soundness of the decisions for buffered families. -/
theorem runSound_stored
    (hs : ∀ ω (s : Fin H.m) st_in prevCuts,
      bufC Ic π C_ord c_o (ExtraQ π (recAnd RL Qf)) s ω st_in prevCuts →
      ∀ E ∈ Set.Ioo P.u P.v,
        E ∉ (execCutsM (storedExec RL (stdRad H K ·.val)) ω s st_in prevCuts : Set ℝ) →
        SoundPrefixes (sched F A_pass stageSign s) ω
          (sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E) (st_in E)) :
    RunSound (J := inputsOfF (storedB2 hD hmap hC₁ hcl hx cellBound G).toSweepProbData
      (storedB2 hD hmap hC₁ hcl hx cellBound G).toFamSweep CM S0 hbuf0 ht) F A_pass stageSign
      (fun ω s _ E => sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E) S0 :=
  runSound_of_buf F A_pass stageSign (storedB2 hD hmap hC₁ hcl hx cellBound G) CM S0 hbuf0 ht _
    fun ω s st_in prevCuts _ hb => hs ω s st_in prevCuts hb

end Run

end

end Anderson3D.GapA.Exec
