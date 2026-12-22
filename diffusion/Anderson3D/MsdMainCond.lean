import Anderson3D.PrefixStageMain
import Anderson3D.MomAvgRun
import Anderson3D.MomFullRows
import Anderson3D.MomTimeFinal
import Anderson3D.MsdLatWin

/-!
# Linear growth and conductivity from the moment input

The good runs are supplied by `DiffuSketch.goodRuns`, which has no hypotheses. The moment input
is a hypothesis of the theorems of this file. `ExactDiffusion` supplies it.

* `growth_and_conductivity_cond_resolventFourth`: for every window `-6 < u ≤ v < 6` and small fixed disorder,
  `Msd.ResolventFourth σ u v` gives linear growth and the conductivity in `L¹(dE)`, with one coefficient `D`.
* `growth_and_conductivity_cond_theoremA`: the hypothesis is `MomRun.TheoremA R` for one choice of rows `R` over `[a, b]`; the window
  satisfies `bandU a b < u ≤ v < bandV a b`.
* `growth_and_conductivity_cond_theoremAll`: every window, from Theorem A for one choice of rows over each compact interval.
* `theoremAll_of_fullRows`: for this it is enough to have Theorem A for the rows of `VarStep.source_full`, with a large step `q`, a large
  depth `D` and `FullRows c N` for all large `N`. That such rows exist is proved (`MomRun.exists_full_rows_ge`).

**The run of `goodRuns` and the run of Theorem A are different, and they need not agree.** Both have rows of the kind `FullRows c N` with
stored data `stdT c.k c.D`. But in `goodRuns` the limit step and the factor are chosen after `σ`, outside exceptional sets which
depend on `σ`, and the constants change from horizon to horizon; in `TheoremA R` the constants come before `σ`. The two meet only
through `Msd.ResolventFourth σ u v`. This contains the true torus Hamiltonian with fair signs and a sequence of heights, and no rows, no
factor and no active sets. It gives `Moment4` and `LatticeFourth`, which are statements on the true operator on `ℤ³`. The coefficient `D` comes from
the good run alone. Only the windows have to be compatible; the good run is restricted (`growth_and_conductivity_sub`).
-/

namespace Anderson3D.MsdLat

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Corollary Anderson3D.Operator Anderson3D.Diffu
open Anderson3D.Stage0Discharge Anderson3D.Multiscale Anderson3D.Dens Anderson3D.FullAssemblyRepaired3 Anderson3D.Bdry
open scoped ENNReal

noncomputable section

/-- The conclusion on the window `(u, v)` with the coefficient `D`: linear growth, and `kubo → |ℓ|² ρ D` in `L¹(K, dE)`. -/
def GrowthAndConductivity (σ u v : ℝ) (D : ℝ → ℝ) : Prop :=
  LinearGrowth σ u v D ∧ ∀ (ℓ : Fin 3 → ℝ) (K : Set ℝ), IsCompact K → K ⊆ Ioo u v →
    Tendsto (fun η : ℝ => ∫⁻ E in K, ‖kubo σ ℓ E η - (((∑ i, ℓ i ^ 2) * (rhoW σ u v E * D E) : ℝ) : ℂ)‖ₑ) (𝓝[>] 0) (𝓝 0)

/-- **Conditional on the fourth moment of the torus resolvent only**, on every window. -/
theorem growth_and_conductivity_cond_resolventFourth {u v : ℝ} (hu : -6 < u) (huv : u ≤ v) (hv : v < 6) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ → Msd.ResolventFourth σ u v → ∃ D : ℝ → ℝ, GrowthAndConductivity σ u v D := by
  obtain ⟨u₀, v₀, h1, h2, h3, h4, σ₁, h5, hR⟩ := DiffuSketch.goodRuns u v hu huv hv
  obtain ⟨σ₂, h6, hac⟩ := acW_small h1 (h2.le.trans (huv.trans h3.le)) h4
  refine ⟨min (min σ₁ σ₂) 6, lt_min (lt_min h5 h6) (by norm_num), fun σ s0 s1 hF => ?_⟩
  have s2 := s1.trans_le (min_le_left _ _)
  obtain ⟨R, hG⟩ := hR σ s0 (s2.trans_le (min_le_left _ _))
  obtain ⟨D, d1, d2⟩ := growth_and_conductivity_sub hG (hac σ s0 (s2.trans_le (min_le_right _ _))) s0 (s1.trans_le (min_le_right _ _)) hu hv
    (Ioo_subset_Ioo h2.le h3.le) (MomTime.moment4_of_resolventFourth hF)
  exact ⟨D, d1, d2 (latticeFourth_of_resolventFourth hF)⟩

/-- **Conditional on Theorem A for one choice of rows over `[a, b]`**, on every window inside the band of the rows. -/
theorem growth_and_conductivity_cond_theoremA {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb} (R : Rows k)
    (hA : MomRun.TheoremA R) {u v : ℝ} (hu : bandU a b < u) (huv : u ≤ v) (hv : v < bandV a b) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ → ∃ D : ℝ → ℝ, GrowthAndConductivity σ u v D := by
  have hs := bandUV_spec ha hab hb
  obtain ⟨σ₁, h1, hF⟩ := MomRun.resolventFourth_of_theoremA R hA
  obtain ⟨σ₂, h2, h⟩ := growth_and_conductivity_cond_resolventFourth (hs.1.trans hu) huv (hv.trans hs.2.2.2.1)
  exact ⟨min σ₁ σ₂, lt_min h1 h2, fun σ s0 s1 =>
    h σ s0 (s1.trans_le (min_le_right _ _)) (hF σ s0 (s1.trans_le (min_le_left _ _)) u v hu huv hv)⟩

/-- **Hypothesis**: over every compact interval in `(-6, 6)`, Theorem A holds for one choice of constants and rows. -/
def TheoremAll : Prop :=
  ∀ (a b : ℝ) (ha : -6 < a) (hab : a ≤ b) (hb : b < 6), ∃ (k : Consts3 ha hab hb) (R : Rows k), MomRun.TheoremA R

/-- `TheoremAll` from Theorem A for the rows of the finished run only, at large steps `q` and large depths `D`. -/
theorem theoremAll_of_fullRows (h : ∀ (a b : ℝ) (ha : -6 < a) (hab : a ≤ b) (hb : b < 6), ∃ q₁ : ℝ, q₁ < 1 ∧ ∀ q : ℝ, q₁ ≤ q → q < 1 →
      ∃ D₁ : ℝ, ∀ D : ℝ, D₁ ≤ D → ∀ (c : Consts4 ha hab hb) (R : Rows c.k), c.k.q = q → c.D = D → (∀ z, R.T z = stdT c.k c.D z) →
        (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → VarStep.FullRows c N) → MomRun.TheoremA R) : TheoremAll := fun a b ha hab hb => by
  obtain ⟨q₁, h1, h2⟩ := h a b ha hab hb
  obtain ⟨q₀, -, g1, g2⟩ := MomRun.exists_full_rows_ge ha hab hb
  obtain ⟨D₁, h3⟩ := h2 (max q₀ q₁) (le_max_right _ _) (max_lt g1 h1)
  obtain ⟨D₀, g3⟩ := g2 (max q₀ q₁) (le_max_left _ _) (max_lt g1 h1)
  obtain ⟨c, R, c1, c2, c3, c4⟩ := g3 (max D₀ D₁) (le_max_left _ _)
  exact ⟨c.k, R, h3 _ (le_max_right _ _) c R c1 c2 c3 c4⟩

/-- **Conditional on `TheoremAll` only**, on every window. -/
theorem growth_and_conductivity_cond_theoremAll (hA : TheoremAll) {u v : ℝ} (hu : -6 < u) (huv : u ≤ v) (hv : v < 6) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ → ∃ D : ℝ → ℝ, GrowthAndConductivity σ u v D := by
  obtain ⟨k, R, h⟩ := hA u v hu huv hv
  have hs := bandUV_spec hu huv hv
  exact growth_and_conductivity_cond_theoremA R h hs.2.1 huv hs.2.2.1

end

end Anderson3D.MsdLat
