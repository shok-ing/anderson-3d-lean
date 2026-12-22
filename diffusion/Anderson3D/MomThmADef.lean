import Anderson3D.MomChainFull
import Anderson3D.MsdGroup
import Anderson3D.MomAvgBlock
import Anderson3D.AugRunAlarm

/-!
# Theorem A: the statement, and the input from steps 4 to 15

Moment proof, steps 1, 2 and 18. Definitions only.

* `stR R z E n ω`: the state of the finished run at the boundary `n` and the energy `E`.
* `Al R z E j₀ n`: the samples alive at the boundary `n`: nothing is pending at the boundaries `j₀, …, n`, and no first trial of the stages
  `j₀, …, n - 1` is exceptional (`badAt`: alarm or inner failure).
* `IsStart z j₀`: `j₀` is the first stage with `z_j ≥ z_m / 100`.
* **`GroupInput R`**: Proposition 5 along the run, for all groups of stages with `t n ≤ (p S)^40 t n'`, `S = log (1 / t_m)`. The leading
  constant is `A₀ ^ p` with `A₀` chosen before `K₀`, `δ` and the horizon.
* **`TheoremA R`**: the average over the good samples (`badEv` fails) of the moments of the final kernel on the final active set, off a finite
  set of energies which depends on the horizon only. The constant `CA` is chosen before `K₀`, `δ` and the horizon; there is no factor `S`.
-/

namespace Anderson3D.MomRun

open scoped BigOperators
open Finset
open Anderson3D Anderson3D.StageState Anderson3D.GapC Anderson3D.Msd
open AndersonTools
open Anderson3D.Multiscale
open Anderson3D.Multiscale.MasterRepair (coreOfRun)
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry Anderson3D.AugSweep Anderson3D.Buf0
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

/-- `log (1 / t)` at the end of the horizon. -/
def Sz (z : Hz k) : ℝ := z.H.zClock z.H.m

/-- The scale of the weight, one number for a horizon. -/
def Rm (z : Hz k) : ℝ := (z.H.clock z.H.m) ^ (-(2 / 10 ^ 20) : ℝ)

/-- The probability of a sample. -/
def pr (z : Hz k) (ω : z.Om) : ℝ := (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)).prob ω

/-- The run with the rows `R`. -/
def runR (R : Rows k) (z : Hz k) (ω : z.Om) (n : ℕ) (hn : n ≤ z.H.m) :=
  run3 (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z) ω n hn

/-- The state at the boundary `n`; after the last boundary it is constant. -/
def stR (R : Rows k) (z : Hz k) (E : ℝ) (n : ℕ) (ω : z.Om) : GlobalStageState z.H.L :=
  (runR R z ω (min n z.H.m) (min_le_right _ _)).state E

/-- The exceptional event of the first trial at position `j` of the stage `n + 1`. -/
def badR (R : Rows k) (z : Hz k) (E : ℝ) (n : ℕ) (hn : n + 1 ≤ z.H.m) (j : ℕ)
    (hj : j < (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order.length) : Finset z.Om :=
  badAt (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩ j hj
    (runAcc3 (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z) n hn E j)

open Classical in
/-- **Alive at the boundary `n`.** -/
def Al (R : Rows k) (z : Hz k) (E : ℝ) (j₀ n : ℕ) : Finset z.Om :=
  univ.filter fun ω => (∀ i, j₀ ≤ i → i ≤ n → (stR R z E i ω).pendingSet = ∅) ∧
    ∀ i (hi : i + 1 ≤ z.H.m), j₀ ≤ i → i < n → ∀ j hj, ω ∉ badR R z E i hi j hj

/-- The start stage. -/
def IsStart (z : Hz k) (j₀ : ℕ) : Prop :=
  j₀ ≤ z.H.J_clear ∧ Sz z / 100 ≤ z.H.zClock j₀ ∧ ∀ i < j₀, z.H.zClock i < Sz z / 100

/-- **Input: Proposition 5 along the run.** -/
def GroupInput (R : Rows k) : Prop :=
  ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₁ → ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ K₀ δ : ℝ, 0 < K₀ → 0 < δ → δ < 1 → ∃ c S₀ : ℝ, 0 < c ∧
    ∀ z : Hz k, z.σ = σ → (z.H.L : ℝ) ≤ 4 * (z.H.clock z.H.m) ^ (-20 : ℝ) → S₀ ≤ Sz z → ∀ j₀, IsStart z j₀ →
      ∃ F : Set ℝ, F.Finite ∧ ∀ E ∈ Set.Ioo z.P.u z.P.v, E ∉ F → ∀ p : ℕ, Even p → 4 ≤ p → (p : ℝ) ≤ K₀ * Sz z ^ (1 - δ) →
        ∀ n n', j₀ ≤ n → n < n' → n' ≤ z.H.m → z.H.clock n ≤ (p * Sz z) ^ 40 * z.H.clock n' →
          GroupStep (pr z) (stR R z E) (Al R z E j₀) z.H.clock (Rm z) p (A₀ ^ p) (Real.exp (-(c * Sz z))) n n'

open Classical in
/-- **Theorem A.** -/
def TheoremA (R : Rows k) : Prop :=
  ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ σ : ℝ, 0 < σ → σ < σ₁ → ∃ CA : ℝ, 1 ≤ CA ∧ ∀ K₀ δ : ℝ, 0 < K₀ → 0 < δ → δ < 1 → ∃ S₀ : ℝ,
    ∀ z : Hz k, z.σ = σ → (z.H.L : ℝ) ≤ 4 * (z.H.clock z.H.m) ^ (-20 : ℝ) → S₀ ≤ Sz z → ∀ j₀, IsStart z j₀ →
      ∃ F : Set ℝ, F.Finite ∧ ∀ E ∈ Set.Ioo z.P.u z.P.v, E ∉ F → ∀ p : ℕ, Even p → 4 ≤ p → (p : ℝ) ≤ K₀ * Sz z ^ (1 - δ) →
        ∀ r : ℕ, ∑ ω ∈ univ.filter (fun ω => ω ∉ badEv (coreOfRun (R.inp z) (R.geo z)) j₀ r),
          pr z ω * endMom (stR R z E z.H.m ω).activeSet (z.H.clock z.H.m) (stR R z E z.H.m ω).fullRes (dT z.H.L) p ≤
            (CA * p) ^ (CA * p) * Fintype.card (Torus3D z.H.L)

end

end Anderson3D.MomRun
