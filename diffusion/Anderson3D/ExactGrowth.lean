import Anderson3D.MsdMainCond
import Anderson3D.MomLocMain
import Anderson3D.MomThmA

/-!
# Exact linear growth and conductivity, without hypotheses

`exact_growth`: for every window `-6 < u ≤ v < 6` and every small fixed disorder there is a coefficient `D` with
`GrowthAndConductivity σ u v D`. `MomRun.exists_groupInput` and `MomRun.ThmA.theoremA_of_groupInput` supply the moment input.

`ExactDiffusion` has the limit law and the other results for the same `D`.
-/

namespace Anderson3D.Exact

open Anderson3D.MsdLat

/-- **Exact growth for smooth packets, and the conductivity**, on every window at small fixed disorder. -/
theorem exact_growth {u v : ℝ} (hu : -6 < u) (huv : u ≤ v) (hv : v < 6) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ → ∃ D : ℝ → ℝ, GrowthAndConductivity σ u v D :=
  growth_and_conductivity_cond_theoremAll (fun a b ha hab hb => by
    obtain ⟨c, N, R, h1, -, h2⟩ := MomRun.exists_groupInput ha hab hb
    exact ⟨c.k, R, MomRun.ThmA.theoremA_of_groupInput R h2⟩) hu huv hv

end Anderson3D.Exact
