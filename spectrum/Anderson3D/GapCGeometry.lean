import Anderson3D.GapCRepair

/-!
# Part C: faithful instantiation of the run-tied geometry contract

`RunGeometryInputs` lists exactly the mathematical inputs of the geometry part of Part C,
with the pending event FIXED to the run's own
pending event `runPendingEv`.  `RunGeometryContract.ofInputs` builds the contract from them
(`stagePendingEv := runPendingEv`; `stagePendingEv_zero` from `runPendingEv_zero`).
-/

namespace Anderson3D.GapC

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

/-- **Part C geometry inputs** with the pending event fixed to the run's own one:
pending-ancestry BFS, post-cutoff abort with covering and the tie
`runFreshPendingEv ⊆ ⋃ postCutoffAbort`, and the retained/omitted terminal split. -/
structure RunGeometryInputs (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) where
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
  /-- Pending-ancestry BFS, verbatim from the original contract. -/
  pending_ancestry_bfs : ∀ {j r : ℕ}, 1 ≤ j → j ≤ H.J_clear → r < j →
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
        ω ∈ runPendingEv P H S0 I r (anc w)))
  /-- Post-cutoff first-abort event. -/
  postCutoffAbort : Fin H.m → Torus3D H.L → Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal)
  /-- Tie to the run: a site newly pending at a post-cutoff stage is an abort. -/
  newPending_sub_abort : ∀ (s : Fin H.m) (y : Torus3D H.L) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal),
    H.J_clear ≤ s.val → ω ∈ runFreshPendingEv P H S0 I s y → ∃ y', ω ∈ postCutoffAbort s y'
  /-- Abort covering, verbatim from the original contract. -/
  postCutoffAbort_cover : ∀ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val →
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
        else ∅)
  /-- Retained/omitted terminal split for the RUN's final family only. -/
  terminal_split :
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
                            (Nat.ceil (I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar))) y))))))


/-- Faithful instantiation: `stagePendingEv := runPendingEv`. -/
def RunGeometryContract.ofInputs {P : ScaleParams} {H : HorizonConfig P}
    {S0 : Stage0StartData P H} {I : RepairedStageReplayInputs P H}
    (G : RunGeometryInputs P H S0 I) : RunGeometryContract P H S0 I where
  C_exp := G.C_exp
  hCexp_ge1 := G.hCexp_ge1
  C_guard := G.C_guard
  hCguard_ge1 := G.hCguard_ge1
  C_clr_rad := G.C_clr_rad
  hCclr_ge1 := G.hCclr_ge1
  c_ord_cut := G.c_ord_cut
  hc_ord_pos := G.hc_ord_pos
  c_clr_cut := G.c_clr_cut
  hc_clr_pos := G.hc_clr_pos
  stagePendingEv := runPendingEv P H S0 I
  stagePendingEv_zero := runPendingEv_zero P H S0 I
  runPending_sub := fun _ _ _ => subset_refl _
  pending_ancestry_bfs := G.pending_ancestry_bfs
  postCutoffAbort := G.postCutoffAbort
  newPending_sub_abort := G.newPending_sub_abort
  postCutoffAbort_cover := G.postCutoffAbort_cover
  terminal_split := G.terminal_split

lemma RunGeometryContract.ofInputs_stagePendingEv {P : ScaleParams} {H : HorizonConfig P}
    {S0 : Stage0StartData P H} {I : RepairedStageReplayInputs P H}
    (G : RunGeometryInputs P H S0 I) :
    (RunGeometryContract.ofInputs G).stagePendingEv = runPendingEv P H S0 I := rfl

end

end Anderson3D.GapC
