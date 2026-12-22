import Anderson3D.PrefixStageMark
import Anderson3D.VarStepSweep
import Anderson3D.AugSweepRun

/-!
# The families of horizons are not empty

The statements about the layers speak about all approaches (`Approach`) with first clock below a threshold (`Below`). Here: such approaches
exist, for every threshold, every small disorder and every limit step off a meagre set, and all factors in `(15/16, 1)` occur in them.

* `exists_approach` : for every positive threshold `τ`, with `t₁ = τ D N`;
* `exists_approach_sample` : one approach with all its parameters, and samples with every finite pattern.
-/

namespace Anderson3D.PrefixStage

open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open Anderson3D.Multiscale Anderson3D.VarStep Anderson3D.AugSweep
open AndersonTools

noncomputable section

variable {a b : ℝ}

/-- **Approaches exist below every threshold.** The numbers `D`, `N` and the interval of steps do not depend on the threshold; `σ₁` does. All
factors in `(15/16, 1)` occur, and the filters are proper. -/
theorem exists_approach (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) : ∃ (D N : ℕ) (α β : ℝ), α < β ∧ 3 / 4 < α ∧ β < 1 ∧
    ∀ τ : ℕ → ℕ → ℝ, (∀ D N, 0 < τ D N) → ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₁ →
      ∃ Z : Set ℝ, IsMeagre Z ∧ ∀ qs ∈ Ioo α β, qs ∉ Z →
        limC ha hab hb D N β σ (τ D N) qs = Ioo (15 / 16) 1 ∧ (∀ κ, NeBot (limL ha hab hb D N β σ (τ D N) qs κ)) ∧
          Approach (limL ha hab hb D N β σ (τ D N) qs) (limC ha hab hb D N β σ (τ D N) qs) qs := by
  obtain ⟨D, N, α, β, h1, h2, -, h4, Z, hZ, H⟩ :=
    exists_horSeq_sweep (ha := ha) (hab := hab) (hb := hb) (fun _ V h h' => sweepEstimate_run V h h') one_pos
  refine ⟨D, N, α, β, h1, h2, h4, fun τ hτ => ?_⟩
  obtain ⟨σ₁, hσ₁, H'⟩ := H (τ D N) (hτ D N)
  refine ⟨σ₁, hσ₁, fun σ s1 s2 => ?_⟩
  -- a sequence for every factor
  have hseq : ∀ qs ∈ Ioo α β, qs ∉ Z → ∀ kf : Factor, Nonempty (HorSeq (fullExtra ha hab hb) D N β qs σ (τ D N) kf ∅) :=
    fun qs hq hn kf => let ⟨S, _⟩ := H' σ s1 s2 qs hq hn kf ∅ countable_empty; ⟨S⟩
  by_cases hne : Nonempty (Mem ha hab hb D N β σ (τ D N))
  · obtain ⟨x₀⟩ := id hne
    have hD : 0 < D := by
      have h := x₀.c.hD
      rw [x₀.depth] at h
      exact_mod_cast h
    obtain ⟨Ec, hEc, hsz⟩ := exists_sizesOK ha hab hb hD s1 x₀.sigma_lt
    refine ⟨Z ∪ Ec, hZ.union (isMeagre_countable hEc), fun qs hq hn => ⟨?_, fun κ => limL_neBot qs κ, ?_⟩⟩
    · refine Subset.antisymm (fun κ h => h.1) fun κ hκ => ?_
      obtain ⟨S⟩ := hseq qs hq (fun h => hn (Or.inl h)) ⟨κ, by linarith [hκ.1], hκ.2.le⟩
      exact mem_limC S hκ
    · exact approach (h2.trans hq.1) hq.2 h4 s1 x₀.sigma_lt (hsz qs ⟨by linarith [hq.1], hq.2.trans h4⟩ fun h => hn (Or.inr h))
  · exact ⟨Z, hZ, fun qs hq hn => (hne ((hseq qs hq hn Factor.one).map fun S => mem S 0)).elim⟩

/-- **One approach with samples.** For every threshold there are parameters below it, an approach in which every factor of `(15/16, 1)`
occurs, and samples with every finite pattern. -/
theorem exists_approach_sample (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (τ : ℕ → ℕ → ℝ) (hτ : ∀ D N, 0 < τ D N) :
    ∃ (D N : ℕ) (β σ t₁ qs : ℝ) (l : ℝ → Filter (Mem ha hab hb D N β σ t₁)), t₁ ≤ τ D N ∧ (∀ κ, NeBot (l κ)) ∧
      Approach l (Ioo (15 / 16) 1) qs ∧ ∀ ξ : Pat, ∃ ω : Smp ha hab hb D N β σ t₁, SampleOn l (Ioo (15 / 16) 1) ω ξ := by
  obtain ⟨D, N, α, β, h1, -, -, H⟩ := exists_approach ha hab hb
  obtain ⟨σ₁, hσ₁, H'⟩ := H τ hτ
  obtain ⟨Z, hZ, h⟩ := H' (σ₁ / 2) (half_pos hσ₁) (half_lt_self hσ₁)
  obtain ⟨qs, hq, hn⟩ : ∃ qs ∈ Ioo α β, qs ∉ Z := by
    obtain ⟨x, hx, hx'⟩ := (dense_of_mem_residual hZ).inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 h1)
    exact ⟨x, hx, hx'⟩
  obtain ⟨g1, g2, g3⟩ := h qs hq hn
  rw [g1] at g3
  exact ⟨D, N, β, σ₁ / 2, τ D N, qs, _, le_rfl, g2, g3, fun ξ => ⟨_, sampleOn_smp g3 ξ⟩⟩

end

end Anderson3D.PrefixStage
