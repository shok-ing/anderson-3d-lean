import Anderson3D.TraceOrliczBridge
import Anderson3D.ResetAndGeometry

/-!
# Theorem B: the form in which steps 24 to 27 deliver it

The true Hamiltonian of the torus at the uniform height `t`, averaged over the signs, integrated over the energies of `[c, d]`,
summed over both sites and divided by the volume. The heights are the final clocks of the runs: bounded ratios, limit `0`.
-/

namespace Anderson3D.Msd

open Filter Topology MeasureTheory
open scoped BigOperators

noncomputable section

/-- Fourth moment of the resolvent on one torus at one height, per unit volume. -/
def torusFourth (L : ℕ) [NeZero L] (σ t c d : ℝ) : ℝ :=
  ((L : ℝ) ^ 3)⁻¹ * ∑ η : Torus3D L → Bool, (TraceBridge.torusProductSpace L).prob η * ∫ E in Set.Icc c d, ∑ x, ∑ l,
    t * ‖TraceBridge.torusRes3DOf L σ η (E + Complex.I * t) x l‖ ^ 2 * (1 + Real.sqrt t * ResetGeom.torusL1Dist L x l) ^ 4

/-- **Theorem B on the torus, along a sequence of horizons.** -/
def ResolventFourth (σ c d : ℝ) : Prop :=
  ∃ (L : ℕ → ℕ) (_ : ∀ m, NeZero (L m)) (t : ℕ → ℝ) (C Q : ℝ), (∀ m, 0 < t m) ∧ (∀ m, t m ≤ 1) ∧ Tendsto t atTop (𝓝 0) ∧
    (∀ m, t m ≤ Q * t (m + 1)) ∧ (∀ m, (t m) ^ (-20 : ℝ) ≤ L m) ∧ ∀ m, torusFourth (L m) σ (t m) c d ≤ C

end

end Anderson3D.Msd
