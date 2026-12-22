import Anderson3D.Defs
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The published theorem of Li and Zhang, as a statement

L. Li and L. Zhang, *Anderson-Bernoulli localization on the three-dimensional lattice and discrete unique
continuation principle*, Duke Math. J. 171 (2022), 327-415, Theorem 1.1 (arXiv 1906.04350v3, page 2).

This file only states their theorem, as the proposition `LiZhangLocalization`, for their operator
`-Δ + δ V` with `V` independent and equal to `0` or `1` with probability one half each. **It is not proved here, and
no file of this development proves it.** Theorems that use it carry it as an explicit hypothesis. The main theorems do not use it.

Printed statement: for `δ > 0` there is `λ_* > 0`, depending on `δ`, such that almost surely, for every
`u : ℤ³ → ℝ` and every `λ ∈ [0, λ_*]`: if `H u = λ u` and `inf_{n ≥ 0} sup_a (1 + |a|)^(-n) |u(a)| < ∞`, then
`inf_{t > 0} sup_a exp(t |a|) |u(a)| < ∞`. Here `|a|` is the Euclidean norm, `Δu(a) = -6 u(a) + ∑_{|b - a| = 1} u(b)`,
and `H u = λ u` is meant pointwise. Pure point spectrum is not part of the theorem.

The proof in the paper is written out for `δ = 1` (Section 3, page 7); the theorem is stated for every `δ > 0`, and it
is the stated theorem that is recorded here. The corollary uses it for small `δ`.

The exponent `n` is a natural number here. For real `n ≥ 0` the statement is equivalent, since a larger `n` makes the
growth condition weaker.
-/

namespace Anderson3D.LiZhang

open MeasureTheory Set

noncomputable section

/-- Euclidean norm of a lattice point. -/
def euclNorm (a : Site3D) : ℝ := Real.sqrt (∑ i : Fin 3, (a i : ℝ) ^ 2)

/-- Their Laplacian: `Δu(a) = -6 u(a) + ∑_{|b - a| = 1} u(b)`. -/
def laplacian (u : Site3D → ℝ) (a : Site3D) : ℝ :=
  -6 * u a + ∑ᶠ b ∈ {b : Site3D | euclNorm (b - a) = 1}, u b

/-- Their operator `H = -Δ + δ V`, acting on arbitrary functions. -/
def lzHam (δ : ℝ) (V u : Site3D → ℝ) (a : Site3D) : ℝ := -laplacian u a + δ * V a * u a

/-- The law on `{0, 1}` with probabilities one half. -/
def zeroOneHalf : Measure ℝ := (1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • Measure.dirac 1

instance : IsProbabilityMeasure zeroOneHalf where
  measure_univ := by
    simp only [zeroOneHalf, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1

/-- The law of their potential: independent values, each with law `zeroOneHalf`. -/
def potentialLaw : Measure (Site3D → ℝ) := Measure.infinitePi fun _ : Site3D => zeroOneHalf

/-- At most polynomial growth: `sup_a (1 + |a|)^(-n) |u(a)| < ∞` for some `n`. -/
def PolyBounded (u : Site3D → ℝ) : Prop :=
  ∃ n : ℕ, BddAbove (range fun a : Site3D => |u a| / (1 + euclNorm a) ^ n)

/-- Exponential decay: `sup_a exp(t |a|) |u(a)| < ∞` for some `t > 0`. -/
def ExpDecay (u : Site3D → ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ BddAbove (range fun a : Site3D => Real.exp (t * euclNorm a) * |u a|)

/-- **Li-Zhang, Theorem 1.1, as a statement.** Not proved in this development. The number `lam` is chosen before the
almost sure event, and one event serves all `u` and all `l ∈ [0, lam]`. -/
def LiZhangLocalization : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ lam : ℝ, 0 < lam ∧ ∀ᵐ V ∂potentialLaw,
    ∀ u : Site3D → ℝ, ∀ l ∈ Icc 0 lam, (∀ a, lzHam δ V u a = l * u a) → PolyBounded u → ExpDecay u

end

end Anderson3D.LiZhang
