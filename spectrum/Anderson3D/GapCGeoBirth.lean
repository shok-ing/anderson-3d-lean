import Anderson3D.GapCGeoNumerics

/-!
# Part C geometry: weaker provenance inputs

Three provenance inputs of `RunGeometryContract.ofProvenanceFull_R` in the form that the construction gives.

* **Sweep (P1).** A rejected tile makes all its active sites pending, so the label of a spatial alarm
  may be farther from the birth than the guard radius `g`. `RunSweepBirthProvenance`: a site
  pending after the sweep is within `g` of an old pending site or of a birth leaf, or it is within
  `gL` of a birth leaf and lies in a pending component of more than `e^{ν z}` sites.
* **Commit (P2).** On a failed heat trial every contacted site is kept pending,
  in addition to the core. A contacted site need not have been pending before the
  commit. `RunCommitLeafProvenance`: a site pending after the commit is within `Rf` of a birth leaf
  of the current stage, or it was already pending and has a large explored set.
* **Installation (T2).** `RunCommitInstallSpecSmall`: an installed site is near a site of an
  *eligible* component. This excludes the third case of (P1) there.
-/

namespace Anderson3D.GapC

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

/-- (P1, birth form) A site pending after the sweep is near an old pending site or a birth leaf
(radius `g`), or it has a birth leaf within `gL` and a large pending component. -/
def RunSweepBirthProvenance (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (g gL : ℕ → ℝ) (Rc : ℕ → ℕ) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) (E : ℝ)
    (y : Torus3D H.L), E ∈ Set.Ioo P.u P.v →
    E ∉ ((runSweepOut P H S0 I ω k hk).stageCuts : Set ℝ) →
    y ∈ ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet →
    (∃ y' ∈ ((repairedRun P H S0 I ω k (Nat.le_of_succ_le hk)).state E).pendingSet,
      (ResetGeom.torusL1Dist H.L y y' : ℝ) ≤ g (k + 1)) ∨
    (∃ y'', (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤ g (k + 1) ∧
      birthLeaf P H I ⟨k, Nat.lt_of_succ_le hk⟩ y'' ω) ∨
    ((∃ y'', (ResetGeom.torusL1Dist H.L y y'' : ℝ) ≤ gL (k + 1) ∧
        birthLeaf P H I ⟨k, Nat.lt_of_succ_le hk⟩ y'' ω) ∧
      Real.exp (Freedman.nuPar * H.zClock (k + 1)) <
        ((StageTrans.pendComp ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet
          (Rc (k + 1)) y).card : ℝ))

/-- (P2, leaf form) A site pending after the commit has a birth leaf within `Rf`, or it was pending
before the commit and `1 + ⌊e^{ν z}⌋` pending sites lie within `D` of it. -/
def RunCommitLeafProvenance (P : ScaleParams) (H : HorizonConfig P)
    (S0 : Stage0StartData P H) (I : RepairedStageReplayInputs P H) (Rf D : ℕ → ℝ) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m)
    (hclear : k + 1 ≤ H.J_clear) (E : ℝ) (x : Torus3D H.L), E ∈ Set.Ioo P.u P.v →
    E ∉ ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
      (runSweepOut P H S0 I ω k hk)).stageCuts : Set ℝ) →
    x ∈ ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
      (runSweepOut P H S0 I ω k hk)).nextState E).pendingSet →
    (∃ y, (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ Rf (k + 1) ∧
      birthLeaf P H I ⟨k, Nat.lt_of_succ_le hk⟩ y ω) ∨
    (x ∈ ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet ∧
      ∃ X : Finset (Torus3D H.L),
        1 + Nat.floor (Real.exp (Freedman.nuPar * H.zClock (k + 1))) ≤ X.card ∧
        ∀ w ∈ X, (ResetGeom.torusL1Dist H.L x w : ℝ) ≤ D (k + 1) ∧
          w ∈ ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet)

/-- (T2, small form) An installed site is within `R4` of a pending site whose component is
eligible, i.e. has at most `e^{ν z}` sites. -/
def RunCommitInstallSpecSmall (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (R4 : ℕ → ℝ) (Rc : ℕ → ℕ) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m)
    (hclear : k + 1 ≤ H.J_clear) (E : ℝ) (v : Torus3D H.L), E ∈ Set.Ioo P.u P.v →
    E ∉ ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
      (runSweepOut P H S0 I ω k hk)).stageCuts : Set ℝ) →
    v ∈ ((I.cm.runCommitReset ω ⟨k, Nat.lt_of_succ_le hk⟩ hclear
      (runSweepOut P H S0 I ω k hk)).nextState E).terminalSet →
    v ∉ ((runSweepOut P H S0 I ω k hk).nextState E).terminalSet →
    ∃ y' ∈ ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet,
      (ResetGeom.torusL1Dist H.L v y' : ℝ) ≤ R4 (k + 1) ∧
      ((StageTrans.pendComp ((runSweepOut P H S0 I ω k hk).nextState E).pendingSet
        (Rc (k + 1)) y').card : ℝ) ≤ Real.exp (Freedman.nuPar * H.zClock (k + 1))

variable {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H}
  {I : RepairedStageReplayInputs P H}

theorem RunSweepGuardProvenance.toBirth {g : ℕ → ℝ} (h : RunSweepGuardProvenance P H S0 I g)
    (gL : ℕ → ℝ) (Rc : ℕ → ℕ) : RunSweepBirthProvenance P H S0 I g gL Rc := by
  intro ω k hk E y hE hnc hy
  rcases h ω k hk E y hE hnc hy with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)

theorem RunCommitComponentProvenance.toLeaf {Rf D : ℕ → ℝ}
    (h : RunCommitComponentProvenance P H S0 I Rf D) : RunCommitLeafProvenance P H S0 I Rf D := by
  intro ω k hk hclear E x hE hnc hx
  obtain ⟨h1, h2 | h2⟩ := h ω k hk hclear E x hE hnc hx
  · exact Or.inl h2
  · exact Or.inr ⟨h1, h2⟩

end

end Anderson3D.GapC
