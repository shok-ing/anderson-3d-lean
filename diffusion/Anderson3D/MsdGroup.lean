import Anderson3D.MsdScale
import Anderson3D.MsdPot
import Anderson3D.StageState

/-!
# Proposition 5: the form in which steps 4 to 15 deliver it

Moment proof, step 5 and step 18. Definitions only.

* `kerSt st`: `t |g|²` on pairs of active sites, zero elsewhere, diagonal included.
* `rhoT L R p`: the weight `1 + (d / R)^p`, `d` the `ℓ¹` distance of the torus. `R` is one number for all stages of a horizon.
* `momSt`: the weighted sum of `kerSt`. `fwdSt`: `α` times the weighted sum of the potential of `kerSt` with the weight `(1 - α) |A|²`.
* `GroupStep`: one group of stages, from `n` to `n'`, with `α = t n' / t n`. `Al n` is the event that the run at the fixed energy is alive
  at the boundary `n`; the observables are zero off it. The right side contains the potential, not the partial sums.
  The constant `A` is of the form `C ^ p`: the cuts represent the weight only up to such a factor, which is lost once per group.
-/

namespace Anderson3D.Msd

open Finset Anderson3D.StageState
open scoped BigOperators

noncomputable section

variable {L : ℕ} [NeZero L]

/-- The `ℓ¹` distance of the torus as a real number. -/
def dT (L : ℕ) [NeZero L] (i j : Torus3D L) : ℝ := (ResetGeom.torusL1Dist L i j : ℝ)

/-- The weight of the moments. -/
def rhoT (L : ℕ) [NeZero L] (R : ℝ) (p : ℕ) : Torus3D L → Torus3D L → ℝ := rhoW (dT L) R p

/-- The kernel of a state, on the whole torus. -/
def kerSt (st : GlobalStageState L) : Matrix (Torus3D L) (Torus3D L) ℝ := fun i l =>
  if i ∈ st.activeSet ∧ l ∈ st.activeSet then st.t * ‖st.fullRes i l‖ ^ 2 else 0

/-- The weighted moment of a state. -/
def momSt (st : GlobalStageState L) (R : ℝ) (p : ℕ) : ℝ := ∑ i, ∑ l, rhoT L R p i l * kerSt st i l

/-- The weighted moment of the chain of a state at a geometric time. -/
def fwdSt (st : GlobalStageState L) (α R : ℝ) (p : ℕ) : ℝ :=
  α * ∑ i, ∑ l, rhoT L R p i l * pot (kerSt st) (fun x => (1 - α) * ‖st.siteA x‖ ^ 2) i l

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- **One group of stages.** -/
def GroupStep (q : Ω → ℝ) (X : ℕ → Ω → GlobalStageState L) (Al : ℕ → Finset Ω) (t : ℕ → ℝ) (R : ℝ) (p : ℕ) (A ε : ℝ)
    (n n' : ℕ) : Prop :=
  ∑ ω, q ω * (if ω ∈ Al n' then momSt (X n' ω) R p else 0) ≤
    A * ∑ ω, q ω * (if ω ∈ Al n then fwdSt (X n ω) (t n' / t n) R p else 0) +
      ε * (∑ ω, q ω * (if ω ∈ Al n then momSt (X n ω) R p else 0) + (L : ℝ) ^ 3)

lemma dT_met : Met (dT L) where
  nn _ _ := Nat.cast_nonneg _
  self i := by unfold dT; rw [ResetGeom.torusL1Dist_self]; exact Nat.cast_zero
  symm i j := by unfold dT; rw [ResetGeom.torusL1Dist_comm]
  tri i j k := by unfold dT; exact_mod_cast ResetGeom.torusL1Dist_triangle L i j k

end

end Anderson3D.Msd
