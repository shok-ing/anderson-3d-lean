import Anderson3D.GapCBFS

/-!
# Part C: snapshot-component exploration and the commit specification

* `explore_pendComp`: an `R`-connected snapshot component (`StageTrans.pendComp`) with at least
  `n + 1` sites contains `n + 1` sites, including the start, all within ordinary distance `n R`
  of the start (BFS exploration).
* `CommitComponentSpec`: the commit-provenance statement in terms of snapshot components (a site
  still pending after the commit was pending after the sweep, and either has a heat-failure birth
  leaf nearby or lies in an oversized component `|B| > e^{ν z}`), which implies
  `CommitComponentProvenance` with `D j = ⌊e^{ν z_j}⌋ R_j`.
* For the concrete operator `commitCoreOfData`, `CommitComponentSpec` follows from the
  installation rule: `failPending ⊆ pending`, and every pending site that is not installed
  (`∉ V_del`) is in a failed group (birth leaf nearby) or an oversized component.
-/

namespace Anderson3D.GapC

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

/-! ## 1. Exploration of an `R`-connected component -/

lemma pendConn_exit {L : ℕ} [NeZero L] {S : Finset (Torus3D L)} {R : ℕ} {x z : Torus3D L}
    (X : Finset (Torus3D L)) (hxX : x ∈ X) (hz : z ∉ X) (h : StageTrans.pendConn S R x z) :
    ∃ a ∈ X, ∃ b, b ∉ X ∧ StageTrans.pendEdge S R a b ∧ StageTrans.pendConn S R x b := by
  revert hz
  induction h with
  | refl => intro hz; exact absurd hxX hz
  | @tail y z' hxy hyz ih =>
    intro hz
    by_cases hy : y ∈ X
    · exact ⟨y, hy, z', hz, hyz, Relation.ReflTransGen.tail hxy hyz⟩
    · exact ih hy

open Classical in
/-- **BFS exploration.** -/
theorem explore_pendComp {L : ℕ} [NeZero L] (S : Finset (Torus3D L)) (R : ℕ) {x : Torus3D L}
    (hx : x ∈ S) : ∀ n : ℕ, n + 1 ≤ (StageTrans.pendComp S R x).card →
      ∃ X : Finset (Torus3D L), x ∈ X ∧ X ⊆ StageTrans.pendComp S R x ∧ X.card = n + 1 ∧
        ∀ w ∈ X, ResetGeom.torusL1Dist L x w ≤ n * R
  | 0, _ => by
    refine ⟨{x}, Finset.mem_singleton_self x, ?_, Finset.card_singleton x, ?_⟩
    · exact Finset.singleton_subset_iff.mpr (StageTrans.mem_pendComp_self hx)
    · intro w hw
      rw [Finset.mem_singleton] at hw
      subst hw
      simp [ResetGeom.torusL1Dist_self]
  | n + 1, h => by
    obtain ⟨X, hxX, hXsub, hXcard, hXd⟩ := explore_pendComp S R hx n (by omega)
    obtain ⟨z, hz, hzX⟩ : ∃ z ∈ StageTrans.pendComp S R x, z ∉ X := by
      by_contra hcon
      have hsub : StageTrans.pendComp S R x ⊆ X := fun z hz => by
        by_contra hzX; exact hcon ⟨z, hz, hzX⟩
      have := Finset.card_le_card hsub
      omega
    obtain ⟨a, haX, b, hbX, hab, hxb⟩ := pendConn_exit X hxX hzX (Finset.mem_filter.mp hz).2
    refine ⟨insert b X, Finset.mem_insert_of_mem hxX, ?_, ?_, ?_⟩
    · refine Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨hab.2.1, hxb⟩, hXsub⟩
    · rw [Finset.card_insert_of_notMem hbX, hXcard]
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · have h1 := ResetGeom.torusL1Dist_triangle L x a w
        have h2 := hXd a haX
        have h3 := hab.2.2
        have : (n + 1) * R = n * R + R := by ring
        omega
      · have h2 := hXd w hw
        have : n * R ≤ (n + 1) * R := Nat.mul_le_mul_right R (Nat.le_succ n)
        omega

/-! ## 2. Commit specification via snapshot components -/

/-- **Commit specification**: a site pending after the commit was pending after
the sweep, and either has a (heat-failure) birth leaf within `Rf (s+1)` or lies in an
`Rc (s+1)`-connected component of the post-sweep pending set with more than `e^{ν z_{s+1}}` sites. -/
def CommitComponentSpec (P : ScaleParams) (H : HorizonConfig P)
    (I : RepairedStageReplayInputs P H) (Rf : ℕ → ℝ) (Rc : ℕ → ℕ) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal) (s : Fin H.m) (hclear : s.val + 1 ≤ H.J_clear)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val) (E : ℝ) (x : Torus3D H.L),
    E ∈ Set.Ioo P.u P.v → E ∉ ((I.cm.runCommitReset ω s hclear pre).stageCuts : Set ℝ) →
    x ∈ ((I.cm.runCommitReset ω s hclear pre).nextState E).pendingSet →
    x ∈ (pre.nextState E).pendingSet ∧
    ((∃ y, (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ Rf (s.val + 1) ∧ birthLeaf P H I s y ω) ∨
     Real.exp (Freedman.nuPar * H.zClock (s.val + 1)) <
       ((StageTrans.pendComp (pre.nextState E).pendingSet (Rc (s.val + 1)) x).card : ℝ))

/-- The component specification implies the provenance used by the BFS, with
`D j = ⌊e^{ν z_j}⌋ Rc_j`. -/
theorem commitComponentProvenance_of_spec (P : ScaleParams) (H : HorizonConfig P)
    (I : RepairedStageReplayInputs P H) {Rf : ℕ → ℝ} {Rc : ℕ → ℕ}
    (hspec : CommitComponentSpec P H I Rf Rc) :
    CommitComponentProvenance P H I Rf
      (fun j => (Nat.floor (Real.exp (Freedman.nuPar * H.zClock j)) : ℝ) * (Rc j : ℝ)) := by
  intro ω s hclear pre E x hE hnc hx
  obtain ⟨hxpre, hcase⟩ := hspec ω s hclear pre E x hE hnc hx
  refine ⟨hxpre, ?_⟩
  rcases hcase with hleaf | hbig
  · exact Or.inl hleaf
  · right
    set N := Nat.floor (Real.exp (Freedman.nuPar * H.zClock (s.val + 1))) with hN
    have hlt : N < (StageTrans.pendComp (pre.nextState E).pendingSet (Rc (s.val + 1)) x).card :=
      (Nat.floor_lt (Real.exp_pos _).le).mpr hbig
    obtain ⟨X, _, hXsub, hXcard, hXd⟩ :=
      explore_pendComp (pre.nextState E).pendingSet (Rc (s.val + 1)) hxpre N (by omega)
    refine ⟨X, by omega, fun w hw => ⟨?_, StageTrans.pendComp_subset _ _ _ (hXsub hw)⟩⟩
    have h := hXd w hw
    show (ResetGeom.torusL1Dist H.L x w : ℝ) ≤ (N : ℝ) * (Rc (s.val + 1) : ℝ)
    exact_mod_cast h

/-! ## 3. The specification for the concrete operator `commitCoreOfData` -/

/-- Repaired inputs whose commit operator is `commitCoreOfData D`. -/
def repairedInputsOfData (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (privSite : PrivCoord → Torus3D H.L)
    (sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite)
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite sw)
    (D : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m), s.val + 1 ≤ H.J_clear →
      ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
        CommitStepData P H (fullOmegaTrueSign ω) s.val pre) :
    RepairedStageReplayInputs P H where
  PrivCoord := PrivCoord
  instFin := inferInstance
  instDec := inferInstance
  PrivVal := PrivVal
  instFinVal := inferInstance
  instDecVal := inferInstance
  P_priv := P_priv
  privSite := privSite
  sw := sw
  ht := ht
  cm := commitCoreOfData P H D

/-- **Installation rule ⇒ commit specification.** If failed groups keep only pending sites and
every pending site that is not installed is in a failed group (birth leaf within `Rf`) or an
oversized component, the concrete operator satisfies `CommitComponentSpec`. -/
theorem commitComponentSpec_of_data (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (privSite : PrivCoord → Torus3D H.L)
    (sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite)
    (ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite sw)
    (D : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m), s.val + 1 ≤ H.J_clear →
      ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
        CommitStepData P H (fullOmegaTrueSign ω) s.val pre)
    {Rf : ℕ → ℝ} {Rc : ℕ → ℕ}
    (hF : ∀ ω s hclear pre E, (D ω s hclear pre).failPending E ⊆ (pre.nextState E).pendingSet)
    (hVspec : ∀ ω s hclear pre E x, E ∈ Set.Ioo P.u P.v →
      E ∉ ((D ω s hclear pre).stageCuts : Set ℝ) →
      x ∈ (pre.nextState E).pendingSet → x ∉ (D ω s hclear pre).V_del E →
      (∃ y, (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ Rf (s.val + 1) ∧
        birthLeaf P H (repairedInputsOfData P H PrivCoord PrivVal P_priv privSite sw ht D) s y ω) ∨
      Real.exp (Freedman.nuPar * H.zClock (s.val + 1)) <
        ((StageTrans.pendComp (pre.nextState E).pendingSet (Rc (s.val + 1)) x).card : ℝ)) :
    CommitComponentSpec P H (repairedInputsOfData P H PrivCoord PrivVal P_priv privSite sw ht D)
      Rf Rc := by
  intro ω s hclear pre E x hE hnc hx
  have hx' : x ∈ (pre.nextState E).pendingSet \ (D ω s hclear pre).V_del E := by
    rw [← commitCoreOfData_no_new_pending P H D hF ω s hclear pre E]
    exact hx
  obtain ⟨hxp, hxV⟩ := Finset.mem_sdiff.mp hx'
  exact ⟨hxp, hVspec ω s hclear pre E x hE hnc hxp hxV⟩

end

end Anderson3D.GapC
