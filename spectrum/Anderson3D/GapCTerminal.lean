import Anderson3D.GapCAssembly

/-!
# Part C: retained / omitted terminal split for the run

For the run's final family, a final terminal `v` is **omitted** iff it was installed late:
by an ordinary sweep at a stage `j ≥ k₁` (`lateOrdInstalled`), or by a clearing commit at a stage
`k₂ ≤ j ≤ H.J_clear` (`lateClrInstalled`); all other final terminals are **retained**.

* Omitted terminals get their witnesses from installation provenance:
  - `SweepInstallProvenance` (Part A): an ordinary installation at stage `j` comes with the late
    reversal flip witness `ordInstallFlipEvent` at `j` ("ordinary installations are covered by
    the flip-only event that some `U_j` occurs within `O(t_j^{-u})`");
  - `CommitInstallSpec` (Part C commit): a clearing installation at `v` has a post-sweep pending
    snapshot site within `R4 (s+1)` ("a successful clearing installation at `x` requires a
    pending snapshot site within `t_j^{-4}`"), which by guard provenance (P1) traces to a pending
    site at `j - 1` or a birth leaf at `j` (the clearing mark).
* The retained metric `d/2 - n/4 ≤ d_{T_ret}` (from the group-addition argument;
  cf. `ResetGeom.torus_multistage_collapsed_metric`) is the input `EarlyTerminalMetric`, stated for
  the concrete run-defined retained set `retainedTerminals`.

`terminal_split_of_provenance` proves the `terminal_split` field, and
`RunGeometryContract.ofProvenanceFull` assembles the whole contract.
-/

namespace Anderson3D.GapC

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H}
  {I : RepairedStageReplayInputs P H}

/-- Late ordinary installation of `v` (stage `k + 1 ≥ k₁`) at energy `E`. -/
def lateOrdInstalled (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (E : ℝ)
    (k₁ : ℕ) (v : Torus3D H.L) : Prop :=
  ∃ (k : ℕ) (hk : k + 1 ≤ H.m), k₁ ≤ k + 1 ∧
    v ∉ ((repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).state E).terminalSet ∧
    v ∈ ((runSweepOut P H S0 I ω k hk).nextState E).terminalSet

/-- Late clearing installation of `v` (stage `k₂ ≤ k + 1 ≤ H.J_clear`) at energy `E`. -/
def lateClrInstalled (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (E : ℝ)
    (k₂ : ℕ) (v : Torus3D H.L) : Prop :=
  ∃ (k : ℕ) (hk : k + 1 ≤ H.m), k₂ ≤ k + 1 ∧ k + 1 ≤ H.J_clear ∧
    v ∉ ((runSweepOut P H S0 I ω k hk).nextState E).terminalSet ∧
    v ∈ ((repairedRun P H S0 I ω (k + 1) hk).state E).terminalSet

open Classical in
/-- Omitted final terminals: installed late. -/
def omittedTerminals (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (E : ℝ)
    (k₁ k₂ : ℕ) : Finset (Torus3D H.L) :=
  (repairedFinalState P H S0 I ω E).terminalSet.filter fun v =>
    lateOrdInstalled P H S0 I ω E k₁ v ∨ lateClrInstalled P H S0 I ω E k₂ v

open Classical in
/-- Retained final terminals: the others. -/
def retainedTerminals (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (E : ℝ)
    (k₁ k₂ : ℕ) : Finset (Torus3D H.L) :=
  (repairedFinalState P H S0 I ω E).terminalSet.filter fun v =>
    ¬ (lateOrdInstalled P H S0 I ω E k₁ v ∨ lateClrInstalled P H S0 I ω E k₂ v)

/-- **Required of Part A (ordinary installation provenance).** -/
def SweepInstallProvenance (P : ScaleParams) (H : HorizonConfig P)
    (I : RepairedStageReplayInputs P H) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (s : Fin H.m) (st_in : ℝ → GlobalStageState H.L)
    (prevCuts : Finset ℝ) (hleg : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) →
      (st_in E).stage = s.val ∧ LegalStageBoundary P H (fullOmegaTrueSign ω) (st_in E))
    (E : ℝ) (v : Torus3D H.L), E ∈ Set.Ioo P.u P.v →
    E ∉ ((I.sw.runSweepReset ω s st_in prevCuts hleg).stageCuts : Set ℝ) →
    v ∈ ((I.sw.runSweepReset ω s st_in prevCuts hleg).nextState E).terminalSet →
    v ∉ (st_in E).terminalSet →
    (H.clock (s.val + 1)) ^ Freedman.aPar < H.lam ∧
      fullOmegaFlips ω ∈ ordInstallFlipEvent H.L H.m (s.val + 1)
        (Nat.ceil (I.sw.C_u * (H.clock (s.val + 1)) ^ (-Freedman.uPar))) v

/-- **Commit installation rule**: a clearing installation has a post-sweep pending snapshot site
within `R4 (s+1)`. -/
def CommitInstallSpec (P : ScaleParams) (H : HorizonConfig P)
    (I : RepairedStageReplayInputs P H) (R4 : ℕ → ℝ) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (s : Fin H.m) (hclear : s.val + 1 ≤ H.J_clear)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val) (E : ℝ) (v : Torus3D H.L),
    E ∈ Set.Ioo P.u P.v → E ∉ ((I.cm.runCommitReset ω s hclear pre).stageCuts : Set ℝ) →
    v ∈ ((I.cm.runCommitReset ω s hclear pre).nextState E).terminalSet →
    v ∉ (pre.nextState E).terminalSet →
    ∃ y' ∈ (pre.nextState E).pendingSet, (ResetGeom.torusL1Dist H.L v y' : ℝ) ≤ R4 (s.val + 1)

/-- **Retained-terminal metric input**, for the run-defined retained set. -/
def EarlyTerminalMetric (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (c_ord_cut c_clr_cut : ℝ) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal),
    (∀ x : Torus3D H.L, ω ∉ runPendingEv P H S0 I H.J_clear x) →
    ∀ (n k₁ k₂ : ℕ), 1 ≤ n →
      (∀ j, j < k₁ → (c_ord_cut / (n : ℝ)) ^ (1 / (3 * Freedman.uPar)) < H.clock j) →
      (∀ j, j < k₂ → (c_clr_cut / (n : ℝ)) ^ (1 / (1 + Freedman.ehPar)) < H.clock j) →
      ∀ E ∈ Set.Ioo P.u P.v, E ∉ (repairedFinalCuts P H S0 I ω : Set ℝ) →
        ∀ x₀ y : Torus3D H.L,
          (ResetGeom.torusL1Dist H.L x₀ y : ℝ) / 2 - (n : ℝ) / 4 ≤
            ResetGeom.collapsedDist H.L (retainedTerminals P H S0 I ω E k₁ k₂) x₀ y

lemma final_cuts_sub {ω : FullOmega H.L H.m I.PrivCoord I.PrivVal} (k : ℕ) (hk : k ≤ H.m) :
    (repairedRun P H S0 I ω k hk).cuts ⊆ repairedFinalCuts P H S0 I ω :=
  run_cuts_mono ω k hk H.m hk le_rfl

/-- **Terminal split for the run**, from installation provenance, guard provenance and the
retained-metric input. -/
theorem terminal_split_of_provenance {g R4 : ℕ → ℝ} {C_clr_rad c_ord_cut c_clr_cut : ℝ}
    (hP1 : SweepGuardProvenance P H I g)
    (hT1 : SweepInstallProvenance P H I) (hT2 : CommitInstallSpec P H I R4)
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
      obtain ⟨hlam, hflip⟩ := hT1 ω ⟨k, Nat.lt_of_succ_le hk⟩ _ _ _ E v hE hnc_sw hvin hvnot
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
      obtain ⟨y', hy'pend, hdy'⟩ := hT2 ω _ hclear _ E v hE hnc_cm hvin' hvnot
      have hnc_sw : E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ) :=
        fun h => hnc_cm (I.cm.commitCuts_mono _ _ _ _ h)
      have hN := hN5 (k + 1) (by omega) hkJ
      refine ⟨k + 1, Finset.mem_Ico.mpr ⟨hk2, by omega⟩, by omega, ?_⟩
      rcases hP1 ω ⟨k, Nat.lt_of_succ_le hk⟩ _ _ _ E y' hE hnc_sw hy'pend with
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
def RunGeometryContract.ofProvenanceFull (P : ScaleParams) (H : HorizonConfig P)
    (S0 : Stage0StartData P H) (I : RepairedStageReplayInputs P H)
    {g Rf D R4 : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i)
    (hP1 : SweepGuardProvenance P H I g) (hP2 : CommitComponentProvenance P H I Rf D)
    (hT1 : SweepInstallProvenance P H I) (hT2 : CommitInstallSpec P H I R4)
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
  RunGeometryContract.ofProvenance P H S0 I hg hP1 hP2 C_exp C_guard C_clr_rad c_ord_cut c_clr_cut
    hCexp_ge1 hCguard_ge1 hCclr_ge1 hc_ord_pos hc_clr_pos hN1 hN2 hN3 hN4 postCutoffAbort
    hleaf_abort hcover
    (fun ω hnoPend _ n k₁ k₂ hn hk₁ hk₂ E hE hnc =>
      terminal_split_of_provenance hP1 hT1 hT2 hN5 hmet ω hnoPend n k₁ k₂ hn hk₁ hk₂ E hE hnc)

end

end Anderson3D.GapC
