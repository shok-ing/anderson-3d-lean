import Anderson3D.GapCExplore
import Anderson3D.GapCGeometry

/-!
# Part C assembly: `RunGeometryContract` from provenance + numerics + the two probabilistic /
terminal inputs

`RunGeometryContract.ofProvenance` builds the run-tied geometry contract with
`stagePendingEv := runPendingEv` from

* `SweepGuardProvenance` (Part A, P1) and `CommitComponentProvenance` (Part C commit, P2; see
  `GapCExplore` for its derivation from the installation rule),
* the four BFS numerics,
* a post-cutoff abort event containing every post-cutoff birth leaf, with its covering
  (`postCutoffAbort_cover`, the feasible-ancestor estimate),
* the retained/omitted terminal split for the run's final family.

The fields `stagePendingEv_zero`, `runPending_sub`, `pending_ancestry_bfs`, and
`newPending_sub_abort` are PROVED.
-/

namespace Anderson3D.GapC

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

/-- A pending site appearing from a clean state has a birth leaf within the guard radius. -/
theorem runFreshPendingEv_birthLeaf {P : ScaleParams} {H : HorizonConfig P}
    {S0 : Stage0StartData P H} {I : RepairedStageReplayInputs P H} {g Rf D : ℕ → ℝ}
    (hP1 : SweepGuardProvenance P H I g) (hP2 : CommitComponentProvenance P H I Rf D)
    (s : Fin H.m) (y : Torus3D H.L) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal)
    (hω : ω ∈ runFreshPendingEv P H S0 I s y) :
    ∃ y'', (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤ g (s.val + 1) ∧ birthLeaf P H I s y'' ω := by
  obtain ⟨E, hE, hnc, hy, hempty⟩ := mem_runFreshPendingEv.mp hω
  have hk : s.val + 1 ≤ H.m := s.isLt
  have hy' := run_succ_pending_sub_sweep hP2 ω s.val hk hE hnc hy
  have hnc' : E ∉ ((runSweepOut P H S0 I ω s.val hk).stageCuts : Set ℝ) :=
    fun h => hnc (runSweepOut_cuts_sub ω s.val hk h)
  rcases hP1 ω ⟨s.val, Nat.lt_of_succ_le hk⟩ _ _ _ E y hE hnc' hy' with
    ⟨y', hy'mem, _⟩ | hleaf
  · exfalso
    have hmem : y' ∈ ((repairedRun P H S0 I ω s.val s.isLt.le).state E).pendingSet := hy'mem
    rw [hempty] at hmem
    exact Finset.notMem_empty y' hmem
  · exact hleaf

/-- **Assembly of the run-tied geometry contract.** -/
def RunGeometryContract.ofProvenance (P : ScaleParams) (H : HorizonConfig P)
    (S0 : Stage0StartData P H) (I : RepairedStageReplayInputs P H)
    {g Rf D : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i)
    (hP1 : SweepGuardProvenance P H I g) (hP2 : CommitComponentProvenance P H I Rf D)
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
  pending_ancestry_bfs := run_pending_ancestry_bfs P H S0 I hg hP1 hP2 hN1 hN2 hN3 hN4
  postCutoffAbort := postCutoffAbort
  newPending_sub_abort := fun s y ω hs hω => by
    obtain ⟨y'', _, hleaf⟩ := runFreshPendingEv_birthLeaf hP1 hP2 s y ω hω
    exact ⟨y'', hleaf_abort s y'' ω hs hleaf⟩
  postCutoffAbort_cover := hcover
  terminal_split := hsplit

end

end Anderson3D.GapC
