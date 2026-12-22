import Anderson3D.VarStepSweep

/-!
# The factor of the rules can be chosen after the sequence of horizons

`HorSeq.setFactor` : the same constants, steps, stage numbers, sides, dampings and clocks with another factor. So a factor outside a
countable set of ties can be chosen before the sequence or after it.
-/

namespace Anderson3D.VarStep

open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- The horizon with another factor. -/
def setFactorHz {k : Consts3 ha hab hb} (z : Hz k) (kf : Factor) : Hz k :=
  { σ := z.σ, hσ0 := z.hσ0, hσ_lt := z.hσ_lt, H := { z.H with κ := kf }, ht0 := z.ht0 }

namespace HorSeq

variable {X : Extra ha hab hb} {D N : ℕ} {β qs σ t₁ : ℝ} {kf : Factor} {M : Set ℝ}

/-- **The same sequence with another factor.** -/
def setFactor (S : HorSeq X D N β qs σ t₁ kf M) (kf' : Factor) : HorSeq X D N β qs σ t₁ kf' M where
  c := S.c
  R := S.R
  z := fun n => setFactorHz (S.z n) kf'
  kappa := fun _ => rfl
  depth := S.depth
  unif := S.unif
  extra := S.extra
  q_lt := S.q_lt
  q_avoid := S.q_avoid
  sigma := S.sigma
  clock_le := S.clock_le
  clock_le_inv := S.clock_le_inv
  L_ge := S.L_ge
  L_le := S.L_le
  q_lim := S.q_lim
  m_lim := S.m_lim
  T_lim := S.T_lim
  reach := S.reach

variable (S : HorSeq X D N β qs σ t₁ kf M) (kf' : Factor)

lemma setFactor_c (n : ℕ) : (S.setFactor kf').c n = S.c n := rfl
lemma setFactor_L (n : ℕ) : ((S.setFactor kf').z n).H.L = (S.z n).H.L := rfl
lemma setFactor_m (n : ℕ) : ((S.setFactor kf').z n).H.m = (S.z n).H.m := rfl
lemma setFactor_clock (n j : ℕ) : ((S.setFactor kf').z n).H.clock j = (S.z n).H.clock j := rfl

end HorSeq

end

end Anderson3D.VarStep
