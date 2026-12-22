import Anderson3D.AugSweepLink
import Anderson3D.DiffuDefs

/-!
# The augmented sweep: the final statement

Theorem 5.1 of the diffusion paper, for the finished run `Dens.run3`. This file contains definitions only.
`SweepEstimate V` is the statement. It is proved in `sweepEstimate_run` (module `AugSweepRun`), for all constants `c` with
`ViolRows c` and small slots (`SmallSlots c`); `exists_slotRows` supplies such constants.

* `recOf st` : the record `(D, a, d, g)` of a stage state, all padded by zero off the active set `D`;
  `a = |A|`, `d = Im r`, `g` the full inverse.
* `StageErr q t r r' sh X` : the eight errors of one stage are at most `X`, each as a map from bounded functions to
  normalized `ℓ²`. The test function is inside, so it may depend on the whole sample.
* `SmallSlots c` : the smallness of all slots. It bounds `λ`, so a larger constant in the estimate cannot replace it.
* `SweepEstimate V` : one constant `C` for `c` and the list of shapes. It does not depend on the disorder, the volume,
  the length of the run, the stage, the energy, the sample or the event `A`. Thresholds for the clock which depend on the
  shapes are absorbed in `C`.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Set Filter Topology
open Anderson3D.StageState Anderson3D.GapA.Exec Anderson3D.GapAL
open Anderson3D.Stage0Discharge Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry
open Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open AndersonTools

noncomputable section

/-- The record of a stage state. -/
def recOf {L : ℕ} [NeZero L] (st : GlobalStageState L) : Diffu.StageRec L where
  D := st.activeSet
  a i := if i ∈ st.activeSet then ‖st.siteA i‖ else 0
  d i := if i ∈ st.activeSet then (st.site i).rExact.im else 0
  g i j := if i ∈ st.activeSet ∧ j ∈ st.activeSet then st.fullRes i j else 0

/-- **The errors of one stage** from the record `r` at clock `t` to the record `r'` at clock `q t` are at most `X`: the
three blocks for `|g|²`, and the two blocks for `g²` without conjugation, with one diagonal `V`, `|V| ≤ 1`. -/
structure StageErr {L : ℕ} [NeZero L] {k : ℕ} (q t : ℝ) (r r' : Diffu.StageRec L) (sh : Fin k → Diffu.Shape) (X : ℝ) :
    Prop where
  F : Diffu.SemiLe L (Diffu.toC (r'.F (q * t) - Diffu.sweepT q (r.F t) * r.F t)) X
  FT : Diffu.SemiLe L (Diffu.toC (r'.F (q * t) - Diffu.sweepT q (r.F t) * r.F t)ᵀ) X
  B : Diffu.SemiLe L (Diffu.toC (r'.B sh (q * t) - Diffu.sweepT q (r.F t) * r.B sh t)) X
  BT : Diffu.SemiLe L (Diffu.toC (r'.B sh (q * t) - Diffu.sweepT q (r.F t) * r.B sh t)ᵀ) X
  C : Diffu.SemiLe L (Diffu.toC (r'.C sh (q * t) -
    (q • r.C sh t + (1 - q) • ((r.B sh t)ᵀ * Diffu.sweepT q (r.F t) * r.B sh t)))) X
  square : ∃ V : Torus3D L → ℂ, (∀ x, ‖V x‖ ≤ 1) ∧
    let w : ℂ := ((1 - q : ℝ) : ℂ)
    let T := (q : ℂ) • (1 - w • (r.K t * Matrix.diagonal V))⁻¹
    Diffu.SemiLe L (r'.B' sh (q * t) - T * r.B' sh t) X ∧
    Diffu.SemiLe L (r'.B' sh (q * t) - T * r.B' sh t)ᵀ X ∧
    Diffu.SemiLe L (r'.C' sh (q * t) -
      ((q : ℂ) • r.C' sh t + w • ((r.B' sh t)ᵀ * Matrix.diagonal V * T * r.B' sh t))) X

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {c : Consts4 ha hab hb}

/-- All slots of all horizons of `c` are small. -/
def SmallSlots (c : Consts4 ha hab hb) : Prop :=
  ∀ (z : Hz c.k) (s : Fin z.H.m) i, SlotSmall (z.I.cfg s i false) c.C_pre

/-- **The sweep estimate** (statement). For every list of shapes there is one constant `C` such that at every late stage
of every horizon there is a random majorant `X`, measurable in the energy, with, off a finite set of energies:
* for every sample, all errors of the stage are at most `X ω E`;
* on every event `A`, `E[X² ; A] ≤ C² t^(2 a₂) P(A) + C t^50`.
With `A` everything this is `E[X²] ≤ C' t^(2 a₂)`. The second term is the crude cost of the bad tiles. It does not have the
factor `P(A)`, because the alarm event of a tile is bounded only without conditioning. -/
def SweepEstimate (V : ViolRows c) : Prop :=
  SmallSlots c → ∀ (k : ℕ) (sh : Fin k → Diffu.Shape), ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : Hz c.k)
    {N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ} {n₀ : ReplayNode z.H.L z.P.Nc z.H.m → ℕ}
    (G₀ : DagRow z (stdT c.k c.D z) N n₀) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS)
    (n : ℕ) (hn : n + 1 ≤ z.H.m), 1 ≤ n → z.H.clock n ^ Freedman.aPar < z.H.lam →
    ∃ X : z.Om → ℝ → ℝ, (∀ ω, Measurable (X ω)) ∧ ∀ E ∈ Ioo z.P.u z.P.v, E ∉ excE V z G₀ G →
      (∀ ω, StageErr z.P.q (z.H.clock n) (recOf ((runOf (V.rows z) G ω n (Nat.le_of_succ_le hn)).state E))
        (recOf ((runOf (V.rows z) G ω (n + 1) hn).state E)) sh (X ω E)) ∧
      ∀ A : Finset z.Om,
        ∑ ω ∈ A, (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)).prob ω * X ω E ^ 2 ≤
          C ^ 2 * z.H.clock n ^ (2 * rateExp) *
            (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)).eventProb A +
          C * z.H.clock n ^ (50 : ℝ)

end

end Anderson3D.AugSweep
