import Anderson3D.GapCGeoTrace

/-!
# Site densities: late installation is an event without energy

`InstallMark j v` is the event, independent of the energy, that charges an installation of the site `v`
in stage `j`. `terminal_step` reads it off the provenance of the run (same argument as in
`GapC.terminal_split_of_birth`), and `terminal_late` treats all stages after a given one.
-/

namespace Anderson3D.Dens

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale Anderson3D.GapC AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H}
  {I : RepairedStageReplayInputs P H}

/-- **Installation mark** of the site `v` in stage `j`: an ordinary installation event, or a clearing
event within `C_clr t_j^-4`. No energy occurs. -/
def InstallMark (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (C_clr_rad : ℝ) (j : ℕ) (v : Torus3D H.L)
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) : Prop :=
  ((H.clock j) ^ Freedman.aPar < H.lam ∧ fullOmegaFlips ω ∈ ordInstallFlipEvent H.L H.m j
    (Nat.ceil (I.sw.C_u * (H.clock j) ^ (-Freedman.uPar))) v) ∨
  (j ≤ H.J_clear ∧ ∃ y : Torus3D H.L,
    (ResetGeom.torusL1Dist H.L v y : ℝ) ≤ C_clr_rad * (H.clock j) ^ (-4 : ℝ) ∧
    (ω ∈ runPendingEv P H S0 I (j - 1) y ∨ ∃ s : Fin H.m, s.val + 1 = j ∧
      (ω ∈ I.sw.ordNumFail s y ∨ ω ∈ I.ht.heatNumFail s y ∨
        ((H.clock j) ^ Freedman.aPar < H.lam ∧ fullOmegaFlips ω ∈ spatialCountAlarmFlipEvent H.L H.m j
          (Nat.ceil (I.sw.C_chi * (H.clock j) ^ (-Freedman.chiPar))) y))))

/-- **One stage**: a site which is terminal after the stage and was not before carries the mark. -/
theorem terminal_step {g gL R4 : ℕ → ℝ} {Rc : ℕ → ℕ} {C_clr_rad : ℝ}
    (hP1 : RunSweepBirthProvenance P H S0 I g gL Rc) (hT1 : RunSweepInstallProvenance P H S0 I)
    (hT2 : RunCommitInstallSpecSmall P H S0 I R4 Rc)
    (hN5 : ∀ j, 1 ≤ j → j ≤ H.J_clear → R4 j + g j ≤ C_clr_rad * (H.clock j) ^ (-4 : ℝ))
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) {E : ℝ}
    (hE : E ∈ Set.Ioo P.u P.v) (hnc : E ∉ ((repairedRun P H S0 I ω (k + 1) hk).cuts : Set ℝ))
    {v : Torus3D H.L} (h1 : v ∈ ((repairedRun P H S0 I ω (k + 1) hk).state E).terminalSet)
    (h0 : v ∉ ((repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).state E).terminalSet) :
    InstallMark P H S0 I C_clr_rad (k + 1) v ω := by
  have hnc_sw : E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ) :=
    fun h => hnc (runSweepOut_cuts_sub ω k hk h)
  by_cases hsw : v ∈ ((runSweepOut P H S0 I ω k hk).nextState E).terminalSet
  · exact Or.inl (hT1 ω k hk E v hE hnc_sw hsw h0)
  by_cases hclear : k + 1 ≤ H.J_clear
  · right
    have hstep : repairedStep P H I ω ⟨k, Nat.lt_of_succ_le hk⟩
        (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)) =
        I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear (runSweepOut P H S0 I ω k hk) :=
      dite_eq_left hclear
    have hnc_cm : E ∉ ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
        (runSweepOut P H S0 I ω k hk)).stageCuts : Set ℝ) := by rw [← hstep]; exact hnc
    have hv : v ∈ ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
        (runSweepOut P H S0 I ω k hk)).nextState E).terminalSet := by rw [← hstep]; exact h1
    obtain ⟨y', hy', hdy', hsmall⟩ := hT2 ω k hk hclear E v hE hnc_cm hv hsw
    have hN := hN5 (k + 1) (by omega) hclear
    have tri : ∀ y'' : Torus3D H.L, (ResetGeom.torusL1Dist H.L v y'' : ℝ) ≤
        ResetGeom.torusL1Dist H.L v y' + ResetGeom.torusL1Dist H.L y' y'' := fun y'' => by
      exact_mod_cast ResetGeom.torusL1Dist_triangle H.L v y' y''
    refine ⟨hclear, ?_⟩
    rcases hP1 ω k hk E y' hE hnc_sw hy' with ⟨y'', hy'', hd⟩ | ⟨y'', hd, hleaf⟩ | ⟨_, hbig⟩
    · refine ⟨y'', by linarith [tri y''], Or.inl ?_⟩
      exact (mem_runPendingEv (j := k + 1 - 1) (by omega)).mpr ⟨E, hE,
        fun h => hnc_sw (I.sw.cuts_mono _ _ _ _ _ h), hy''⟩
    · exact ⟨y'', by linarith [tri y''], Or.inr ⟨⟨k, Nat.lt_of_succ_le hk⟩, rfl, hleaf⟩⟩
    · exact absurd hbig (not_lt.mpr hsmall)
  · exfalso
    have hstep : repairedStep P H I ω ⟨k, Nat.lt_of_succ_le hk⟩
        (repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)) = runSweepOut P H S0 I ω k hk :=
      dite_eq_right hclear
    refine hsw ?_
    rw [← hstep]; exact h1

/-- **All later stages**: a site terminal at `n₂` and not at `n₁` carries a mark of a stage in between. -/
theorem terminal_late {g gL R4 : ℕ → ℝ} {Rc : ℕ → ℕ} {C_clr_rad : ℝ}
    (hP1 : RunSweepBirthProvenance P H S0 I g gL Rc) (hT1 : RunSweepInstallProvenance P H S0 I)
    (hT2 : RunCommitInstallSpecSmall P H S0 I R4 Rc)
    (hN5 : ∀ j, 1 ≤ j → j ≤ H.J_clear → R4 j + g j ≤ C_clr_rad * (H.clock j) ^ (-4 : ℝ))
    (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (hm : n₂ ≤ H.m) {E : ℝ}
    (hE : E ∈ Set.Ioo P.u P.v) (hnc : E ∉ ((repairedRun P H S0 I ω n₂ hm).cuts : Set ℝ))
    {v : Torus3D H.L} (h2 : v ∈ ((repairedRun P H S0 I ω n₂ hm).state E).terminalSet)
    (h1 : v ∉ ((repairedRun P H S0 I ω n₁ (h.trans hm)).state E).terminalSet) :
    ∃ j, n₁ < j ∧ j ≤ n₂ ∧ InstallMark P H S0 I C_clr_rad j v ω := by
  induction n₂, h using Nat.le_induction with
  | base => exact absurd h2 h1
  | succ n₂ h ih =>
    by_cases hv : v ∈ ((repairedRun P H S0 I ω n₂ (Nat.le_of_succ_le hm)).state E).terminalSet
    · obtain ⟨j, g1, g2, g3⟩ := ih (Nat.le_of_succ_le hm)
        (fun hc => hnc (run_cuts_mono ω n₂ (Nat.le_of_succ_le hm) (n₂ + 1) (Nat.le_succ n₂) hm hc)) hv h1
      exact ⟨j, g1, by omega, g3⟩
    · exact ⟨n₂ + 1, by omega, le_rfl, terminal_step hP1 hT1 hT2 hN5 ω n₂ hm hE hnc h2 hv⟩

end

end Anderson3D.Dens
