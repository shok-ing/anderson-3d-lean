import Anderson3D.PrefixTree
import Anderson3D.HeatProcessExec3

/-!
# The numbers of a stage which a heat box reads

`CtxNums` : clock, `lam`, final clock, constants, rounded sizes and comparisons of the sizes with integers, along the limit.
-/

namespace Anderson3D.PrefixClear

open Filter Topology Set Anderson3D Anderson3D.PrefixTree
open AndersonTools AndersonTools.Freedman

noncomputable section

/-- **The numbers of a stage.** `τ` is the clock, `lm` the disorder scale, `τf` the last clock, `A`, `cd`, `ci` the constants of the heat
entry (`heatEntryABound`, `heatEntryCD`, `heatEntryCin`). -/
structure CtxNums {X : Type*} (l : ℝ → Filter X) (C : Set ℝ) (τ lm τf A cd ci : ℝ → X → ℝ) : Prop where
  t : TameOn l C τ
  t0 : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, c ≤ τ κ x
  cD : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, c ≤ cd κ x * τ κ x
  lam : TameOn l C lm
  gap : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, c ≤ lm κ x ^ 2 - τ κ x
  tf : TameOn l C τf
  Ab : TameOn l C A
  late : StableOn l C fun κ x => decide (τ κ x ^ aPar < lm κ x)
  J : StableOn l C fun κ x => Nat.ceil (4 * (1 + Replay.logClock (τ κ x)))
  N : StableOn l C fun κ x => Nat.floor (τ κ x ^ (-(1 + ehPar)))
  Mi : StableOn l C fun κ x => Nat.ceil (ci κ x * τ κ x ^ (-6040 : ℝ))
  Mc : StableOn l C fun κ x => Nat.ceil (4 * τ κ x ^ (-80 : ℝ))
  hop : StableOn l C fun κ x => Nat.ceil (τ κ x ^ (-uPar))
  s4 : ∀ m : ℕ, StableOn l C fun κ x => decide (τ κ x ^ (-(4 / 1000 : ℝ)) ≤ (m : ℝ))
  s5 : ∀ m : ℕ, StableOn l C fun κ x => decide (τ κ x ^ (-(5 / 1000 : ℝ)) ≤ (m : ℝ))
  s9 : ∀ m : ℕ, StableOn l C fun κ x => decide (τ κ x ^ (-(1 / (10 : ℝ) ^ 9)) ≤ (m : ℝ))
  sr : ∀ m : ℕ, StableOn l C fun κ x => decide ((m : ℝ) ≤ 10 * τ κ x ^ (-chiPar))
  sT : ∀ m : ℕ, StableOn l C fun κ x => decide ((m : ℝ) < τ κ x ^ (-(1 + ehPar)))

end

end Anderson3D.PrefixClear
