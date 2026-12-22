import Anderson3D.GapCRunRestricted

/-!
# Part C: the order-free ("sort by nominal size") terminal metric

"Sort all families through any current clock by increasing *nominal* `M`. The metric depends only
on the union." `sorted_families_collapsed_metric` formalises this: for an *unordered* finite
collection `F` of families of groups, with sizes `≤ M f` and separation `D f`, if for every family
the families of no larger nominal size have total cost `∑ 2M ≤ D f / 6`, `2 M f < D f / 3`, and
`∑ 6M/D ≤ 1/2`, then `d/2 - ∑ 2M ≤ d_T` for the union `T`. The proof adds the families in
increasing `M` (induction on the maximal family, `Finset.induction_on_max_value`), applying
`ResetGeom.torus_collapsed_metric_group_step` at each step.

`RetainedFamilyCover` is the corresponding order-free form of `RetainedGroupCover`, and
`earlyTerminalMetric_of_familyCover` derives `EarlyTerminalMetric` from it.
-/

namespace Anderson3D.GapC

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

/-- **Order-free multi-family collapsed metric.** -/
theorem sorted_families_collapsed_metric {L : ℕ} [NeZero L] (hL : 3 ≤ L) {κ γ : Type*}
    [DecidableEq κ] [DecidableEq γ] (Groups : κ → Finset γ) (grp : κ → γ → Finset (Torus3D L))
    (M : κ → ℕ) (D : κ → ℝ) (F : Finset κ)
    (hDpos : ∀ f ∈ F, 0 < D f)
    (hsize : ∀ f ∈ F, ∀ g ∈ Groups f, (grp f g).card ≤ M f)
    (hsep : ∀ f ∈ F, ∀ g₁ ∈ Groups f, ∀ g₂ ∈ Groups f, g₁ ≠ g₂ →
      ∀ u ∈ grp f g₁, ∀ v ∈ grp f g₂, D f ≤ (ResetGeom.torusL1Dist L u v : ℝ))
    (hb : ∀ f ∈ F, ∑ f' ∈ (F.erase f).filter (fun f' => M f' ≤ M f), 2 * (M f' : ℝ) ≤ D f / 6)
    (hM : ∀ f ∈ F, 2 * (M f : ℝ) < D f / 3)
    (hslope : ∑ f ∈ F, 6 * (M f : ℝ) / D f ≤ 1 / 2) (x y : Torus3D L) :
    (1 / 2 : ℝ) * (ResetGeom.torusL1Dist L x y : ℝ) - ∑ f ∈ F, 2 * (M f : ℝ) ≤
      ResetGeom.collapsedDist L (F.biUnion fun f => (Groups f).biUnion (grp f)) x y := by
  have key : ∀ s : Finset κ, s ⊆ F → ∀ x y : Torus3D L,
      (1 - ∑ f ∈ s, 6 * (M f : ℝ) / D f) * (ResetGeom.torusL1Dist L x y : ℝ) -
        ∑ f ∈ s, 2 * (M f : ℝ) ≤
      ResetGeom.collapsedDist L (s.biUnion fun f => (Groups f).biUnion (grp f)) x y := by
    intro s
    induction s using Finset.induction_on_max_value M with
    | empty =>
      intro _ x y
      simp only [Finset.sum_empty, sub_zero, one_mul, Finset.biUnion_empty]
      exact ResetGeom.collapsedDist_ge_torusL1Dist_empty hL x y
    | insert a s ha hmax ih =>
      intro hsub x y
      have hsF : s ⊆ F := fun z hz => hsub (Finset.mem_insert_of_mem hz)
      have haF : a ∈ F := hsub (Finset.mem_insert_self a s)
      have hDa := hDpos a haF
      set A : ℝ := 1 - ∑ f ∈ s, 6 * (M f : ℝ) / D f with hAdef
      set B : ℝ := ∑ f ∈ s, 2 * (M f : ℝ) with hBdef
      have hterm_nn : ∀ f ∈ F, 0 ≤ 6 * (M f : ℝ) / D f :=
        fun f hf => div_nonneg (by positivity) (hDpos f hf).le
      have hSs_le : ∑ f ∈ s, 6 * (M f : ℝ) / D f ≤ ∑ f ∈ F, 6 * (M f : ℝ) / D f :=
        Finset.sum_le_sum_of_subset_of_nonneg hsF (fun f hf _ => hterm_nn f hf)
      have hSs_nn : 0 ≤ ∑ f ∈ s, 6 * (M f : ℝ) / D f :=
        Finset.sum_nonneg (fun f hf => hterm_nn f (hsF hf))
      have hA_half : 1 / 2 ≤ A := by rw [hAdef]; linarith
      have hA_le1 : A ≤ 1 := by rw [hAdef]; linarith
      have hB0 : 0 ≤ B := Finset.sum_nonneg (fun f _ => by positivity)
      have hBa : B ≤ D a / 6 := by
        refine le_trans ?_ (hb a haF)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun f _ _ => by positivity)
        intro z hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hsF hz⟩, hmax z hz⟩
        rintro rfl
        exact ha hz
      have hMa := hM a haF
      have hAD : D a / 2 ≤ A * D a := by nlinarith
      have hgap : 2 * (M a : ℝ) < A * D a - B := by linarith
      have hstep := ResetGeom.torus_collapsed_metric_group_step hL
        (s.biUnion fun f => (Groups f).biUnion (grp f)) (Groups a) (grp a)
        (by linarith : (0 : ℝ) ≤ A) hA_le1 hB0 hgap (hsize a haF) (hsep a haF)
        (fun x y => ih hsF x y) x y
      have hunion : (insert a s).biUnion (fun f => (Groups f).biUnion (grp f)) =
          (s.biUnion fun f => (Groups f).biUnion (grp f)) ∪ (Groups a).biUnion (grp a) := by
        rw [Finset.biUnion_insert, Finset.union_comm]
      rw [hunion, Finset.sum_insert ha, Finset.sum_insert ha]
      have hX : D a / 3 ≤ A * D a - B := by linarith
      have hfrac : 2 * (M a : ℝ) / (A * D a - B) ≤ 6 * (M a : ℝ) / D a := by
        calc 2 * (M a : ℝ) / (A * D a - B) ≤ 2 * (M a : ℝ) / (D a / 3) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hX
          _ = 6 * (M a : ℝ) / D a := by field_simp; ring
      have hd0 : (0 : ℝ) ≤ (ResetGeom.torusL1Dist L x y : ℝ) := Nat.cast_nonneg _
      have hcoef : (1 - (6 * (M a : ℝ) / D a + ∑ f ∈ s, 6 * (M f : ℝ) / D f)) ≤
          A - 2 * (M a : ℝ) / (A * D a - B) := by rw [hAdef]; linarith
      have hmul := mul_le_mul_of_nonneg_right hcoef hd0
      have hB : (2 * (M a : ℝ) + ∑ f ∈ s, 2 * (M f : ℝ)) = B + 2 * (M a : ℝ) := by
        rw [hBdef]; ring
      rw [hB]
      linarith
  have h := key F le_rfl x y
  have hd0 : (0 : ℝ) ≤ (ResetGeom.torusL1Dist L x y : ℝ) := Nat.cast_nonneg _
  have : (1 / 2 : ℝ) * (ResetGeom.torusL1Dist L x y : ℝ) ≤
      (1 - ∑ f ∈ F, 6 * (M f : ℝ) / D f) * (ResetGeom.torusL1Dist L x y : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hd0
  linarith

/-- **Retained family cover** (order-free form of `RetainedGroupCover`). -/
def RetainedFamilyCover (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (c_ord_cut c_clr_cut : ℝ) : Prop :=
  ∀ (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal),
    (∀ x : Torus3D H.L, ω ∉ runPendingEv P H S0 I H.J_clear x) →
    ∀ (n k₁ k₂ : ℕ), 1 ≤ n →
      (∀ j, j < k₁ → (c_ord_cut / (n : ℝ)) ^ (1 / (3 * Freedman.uPar)) < H.clock j) →
      (∀ j, j < k₂ → (c_clr_cut / (n : ℝ)) ^ (1 / (1 + Freedman.ehPar)) < H.clock j) →
      ∀ E ∈ Set.Ioo P.u P.v, E ∉ (repairedFinalCuts P H S0 I ω : Set ℝ) →
        ∃ (κ γ : Type) (_ : DecidableEq κ) (_ : DecidableEq γ) (F : Finset κ)
          (Groups : κ → Finset γ) (grp : κ → γ → Finset (Torus3D H.L)) (M : κ → ℕ) (D : κ → ℝ),
          (∀ f ∈ F, 0 < D f) ∧
          (∀ f ∈ F, ∀ g ∈ Groups f, (grp f g).card ≤ M f) ∧
          (∀ f ∈ F, ∀ g₁ ∈ Groups f, ∀ g₂ ∈ Groups f, g₁ ≠ g₂ →
            ∀ u ∈ grp f g₁, ∀ v ∈ grp f g₂, D f ≤ (ResetGeom.torusL1Dist H.L u v : ℝ)) ∧
          (∀ f ∈ F, ∑ f' ∈ (F.erase f).filter (fun f' => M f' ≤ M f), 2 * (M f' : ℝ) ≤ D f / 6) ∧
          (∀ f ∈ F, 2 * (M f : ℝ) < D f / 3) ∧
          (∑ f ∈ F, 6 * (M f : ℝ) / D f ≤ 1 / 2) ∧
          (∑ f ∈ F, 2 * (M f : ℝ) ≤ (n : ℝ) / 4) ∧
          (∀ v ∈ retainedTerminals P H S0 I ω E k₁ k₂, ∃ f ∈ F, ∃ g ∈ Groups f, v ∈ grp f g)

/-- **Family cover ⇒ retained-terminal metric.** -/
theorem earlyTerminalMetric_of_familyCover (P : ScaleParams) (H : HorizonConfig P)
    (S0 : Stage0StartData P H) (I : RepairedStageReplayInputs P H) {c_ord_cut c_clr_cut : ℝ}
    (hcov : RetainedFamilyCover P H S0 I c_ord_cut c_clr_cut) :
    EarlyTerminalMetric P H S0 I c_ord_cut c_clr_cut := by
  intro ω hnoPend n k₁ k₂ hn hk₁ hk₂ E hE hnc x₀ y
  obtain ⟨κ, γ, hκ, hγ, F, Groups, grp, M, D, hDpos, hsize, hsep, hb, hM, hslope, hdef, hcover⟩ :=
    hcov ω hnoPend n k₁ k₂ hn hk₁ hk₂ E hE hnc
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  have hmet := sorted_families_collapsed_metric hL3 Groups grp M D F hDpos hsize hsep hb hM hslope
    x₀ y
  have hsub : retainedTerminals P H S0 I ω E k₁ k₂ ⊆
      F.biUnion fun f => (Groups f).biUnion (grp f) := by
    intro v hv
    obtain ⟨f, hf, g, hg, hvg⟩ := hcover v hv
    exact Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_biUnion.mpr ⟨g, hg, hvg⟩⟩
  have hanti := collapsedDist_antitone hL3 hsub x₀ y
  linarith

end

end Anderson3D.GapC
