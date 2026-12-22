import Anderson3D.MsdLimit

/-!
# The fourth moment as a hypothesis

`Moment4 σ u v` : for every real smooth filter `F` with compact support in `(u, v)`, the mean fourth moment of the position of
`exp(-iTH) F(H) e₀` is at most `C T²` for large `T`. It is a hypothesis of the theorem on linear growth, and is
proved in `MomTimeFinal` from the bound on the tori.
-/

namespace Anderson3D.Diffu

open Set Anderson3D.Operator

/-- **Uniform fourth moments** for the filtered origin. -/
def Moment4 (σ u v : ℝ) : Prop :=
  ∀ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F → tsupport F ⊆ Ioo u v → FourthMoment σ F (siteBasis 0)

end Anderson3D.Diffu
