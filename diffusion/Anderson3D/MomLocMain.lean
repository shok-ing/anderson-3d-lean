import Anderson3D.MomLocGroup
import Anderson3D.MomFullRows

/-!
# `GroupInput` without hypotheses

* **`exists_groupInput`**: for every band there are constants and rows of the run for which `GroupInput R` holds.
-/

namespace Anderson3D.MomRun

open Anderson3D Anderson3D.Multiscale Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.AugSweep Anderson3D.VarStep

/-- **`GroupInput` for one choice of constants.** -/
theorem exists_groupInput {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ (c : Consts4 ha hab hb) (N : ℕ) (R : Rows c.k), FullRows c N ∧ (∀ z, R.T z = stdT c.k c.D z) ∧ GroupInput R := by
  obtain ⟨c, N, R, h, hT⟩ := exists_full_rows ha hab hb
  exact ⟨c, N, R, h, hT, groupInput h R hT⟩

end Anderson3D.MomRun
