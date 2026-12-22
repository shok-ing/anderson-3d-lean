import Anderson3D.GapCTerminal

/-!
# Part C: the retained-terminal metric from group structure

Reduces `EarlyTerminalMetric` to a purely combinatorial covering statement
`RetainedGroupCover`: the run's retained terminals are covered by families `j < N` (sorted by
nominal size, independently of chronology) of groups of at most `M j` sites,
pairwise separated by `D j` within each family, with the summability conditions of
`ResetGeom.torus_multistage_collapsed_metric` and total deficit `∑ 2 M_j ≤ n / 4`.

Also proves antitonicity of the collapsed distance in the terminal set.
-/

namespace Anderson3D.GapC

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

lemma collapsedLenNat_antitone {V : Type*} [DecidableEq V] {T T' : Finset V} (h : T ⊆ T') :
    ∀ p : List V, ResetGeom.collapsedLenNat T' p ≤ ResetGeom.collapsedLenNat T p
  | [] => le_rfl
  | [_] => le_rfl
  | x :: y :: rest => by
    have ih := collapsedLenNat_antitone h (y :: rest)
    simp only [ResetGeom.collapsedLenNat]
    by_cases hT : x ∈ T ∨ y ∈ T
    · have hT' : x ∈ T' ∨ y ∈ T' := hT.imp (fun hx => h hx) (fun hy => h hy)
      simp only [hT, hT', ↓reduceIte]
      omega
    · by_cases hT' : x ∈ T' ∨ y ∈ T'
      · simp only [hT, hT', ↓reduceIte]; omega
      · simp only [hT, hT', ↓reduceIte]; omega

/-- More terminals can only shorten collapsed distances. -/
lemma collapsedDist_antitone {L : ℕ} [NeZero L] (hL : 3 ≤ L) {T T' : Finset (Torus3D L)}
    (h : T ⊆ T') (x y : Torus3D L) :
    ResetGeom.collapsedDist L T' x y ≤ ResetGeom.collapsedDist L T x y := by
  unfold ResetGeom.collapsedDist
  obtain ⟨p, hp, hlen⟩ := ResetGeom.exists_path_eq_collapsedDistNat hL T x y
  have h1 := ResetGeom.collapsedDistNat_le_of_path T' hp
  have h2 := collapsedLenNat_antitone h p
  exact_mod_cast h1.trans (h2.trans hlen.le)

lemma mem_T_stage {L : ℕ} [NeZero L] (ι : ℕ → Type*) (Groups : (j : ℕ) → Finset (ι j))
    (grp : (j : ℕ) → ι j → Finset (Torus3D L)) :
    ∀ (N j : ℕ), j < N → ∀ g ∈ Groups j, ∀ v ∈ grp j g,
      v ∈ (Nat.rec (motive := fun _ => Finset (Torus3D L)) ∅
        (fun j prev => prev ∪ (Groups j).biUnion (grp j)) N : Finset (Torus3D L))
  | 0, _, hj, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | N + 1, j, hj, g, hg, v, hv => by
    show v ∈ (Nat.rec (motive := fun _ => Finset (Torus3D L)) ∅
        (fun j prev => prev ∪ (Groups j).biUnion (grp j)) N : Finset (Torus3D L)) ∪
      (Groups N).biUnion (grp N)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact Finset.mem_union_left _ (mem_T_stage ι Groups grp N j hlt g hg v hv)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hg, hv⟩)

/-- **Retained group cover** (the structure of the retained terminal families). -/
def RetainedGroupCover (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (c_ord_cut c_clr_cut : ℝ) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal),
    (∀ x : Torus3D H.L, ω ∉ runPendingEv P H S0 I H.J_clear x) →
    ∀ (n k₁ k₂ : ℕ), 1 ≤ n →
      (∀ j, j < k₁ → (c_ord_cut / (n : ℝ)) ^ (1 / (3 * Freedman.uPar)) < H.clock j) →
      (∀ j, j < k₂ → (c_clr_cut / (n : ℝ)) ^ (1 / (1 + Freedman.ehPar)) < H.clock j) →
      ∀ E ∈ Set.Ioo P.u P.v, E ∉ (repairedFinalCuts P H S0 I ω : Set ℝ) →
        ∃ (N : ℕ) (ι : ℕ → Type) (_ : ∀ j, DecidableEq (ι j)) (Groups : (j : ℕ) → Finset (ι j))
          (grp : (j : ℕ) → ι j → Finset (Torus3D H.L)) (M : ℕ → ℕ) (D : ℕ → ℝ),
          (∀ j < N, 0 < D j) ∧
          (∀ j < N, ∀ g ∈ Groups j, (grp j g).card ≤ M j) ∧
          (∀ j < N, ∀ g₁ ∈ Groups j, ∀ g₂ ∈ Groups j, g₁ ≠ g₂ →
            ∀ u ∈ grp j g₁, ∀ v ∈ grp j g₂, D j ≤ (ResetGeom.torusL1Dist H.L u v : ℝ)) ∧
          (∀ j < N, ∑ k ∈ Finset.range j, (2 * (M k : ℝ)) ≤ D j / 6) ∧
          (∀ j < N, 2 * (M j : ℝ) < D j / 3) ∧
          (∑ j ∈ Finset.range N, 6 * (M j : ℝ) / D j ≤ 1 / 2) ∧
          (∑ j ∈ Finset.range N, (2 * (M j : ℝ)) ≤ (n : ℝ) / 4) ∧
          (∀ v ∈ retainedTerminals P H S0 I ω E k₁ k₂,
            ∃ j < N, ∃ g ∈ Groups j, v ∈ grp j g)

/-- **Group cover ⇒ retained-terminal metric.** -/
theorem earlyTerminalMetric_of_groupCover (P : ScaleParams) (H : HorizonConfig P)
    (S0 : Stage0StartData P H) (I : RepairedStageReplayInputs P H) {c_ord_cut c_clr_cut : ℝ}
    (hcov : RetainedGroupCover P H S0 I c_ord_cut c_clr_cut) :
    EarlyTerminalMetric P H S0 I c_ord_cut c_clr_cut := by
  intro ω hnoPend n k₁ k₂ hn hk₁ hk₂ E hE hnc x₀ y
  obtain ⟨N, ι, hdec, Groups, grp, M, D, hDpos, hsize, hsep, hb, hM, hslope, hdef, hcover⟩ :=
    hcov ω hnoPend n k₁ k₂ hn hk₁ hk₂ E hE hnc
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  have hmet := ResetGeom.torus_multistage_collapsed_metric hL3 N ι Groups grp M D hDpos hsize hsep
    hb hM hslope x₀ y
  have hsub : retainedTerminals P H S0 I ω E k₁ k₂ ⊆
      (Nat.rec (motive := fun _ => Finset (Torus3D H.L)) ∅
        (fun j prev => prev ∪ (Groups j).biUnion (grp j)) N : Finset (Torus3D H.L)) := by
    intro v hv
    obtain ⟨j, hj, g, hg, hvg⟩ := hcover v hv
    exact mem_T_stage ι Groups grp N j hj g hg v hvg
  have hanti := collapsedDist_antitone hL3 hsub x₀ y
  linarith

end

end Anderson3D.GapC
