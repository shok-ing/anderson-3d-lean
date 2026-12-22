import Anderson3D.VarStepSweep

/-!
# Constants for the finished run with all rows used in the moment estimate

`VarStep.source_full`, unpacked. The conclusions are the hypotheses on `c`, `N`, `R` of the assembly of `GroupInput R`:
`FullRows c N`, and rows `R` whose stored data are the standard ones. No hypothesis besides the band.

* **`exists_full_rows_ge`**: at every large step `q` and every large depth `D`, for all large `N`.
* **`exists_full_rows`**: for one choice of constants.
-/

namespace Anderson3D.MomRun

open Anderson3D Anderson3D.Multiscale Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.AugSweep Anderson3D.VarStep

variable {a b : ℝ}

/-- **All rows at every large step and every large depth.** -/
theorem exists_full_rows_ge (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ q₀ : ℝ, 3 / 4 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ ≤ q → q < 1 → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
      ∃ (c : Consts4 ha hab hb) (R : Rows c.k), c.k.q = q ∧ c.D = D ∧ (∀ z, R.T z = stdT c.k c.D z) ∧
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → FullRows c N := by
  obtain ⟨q₀, h1, h2, h⟩ := source_full ha hab hb
  refine ⟨q₀, h1, h2, fun q hq hq1 => ?_⟩
  obtain ⟨D₀, hD⟩ := h q hq hq1
  refine ⟨D₀, fun D hDD => ?_⟩
  obtain ⟨c, R, c1, c2, hR, -, -, hN⟩ := hD D hDD
  exact ⟨c, R, c1, c2, hR, hN⟩

/-- **All rows for one choice of constants.** -/
theorem exists_full_rows (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ (c : Consts4 ha hab hb) (N : ℕ) (R : Rows c.k), FullRows c N ∧ ∀ z, R.T z = stdT c.k c.D z := by
  obtain ⟨q₀, -, h2, h⟩ := exists_full_rows_ge ha hab hb
  obtain ⟨D₀, hD⟩ := h q₀ le_rfl h2
  obtain ⟨c, R, -, -, hR, N₀, hN⟩ := hD D₀ le_rfl
  exact ⟨c, N₀, R, hN N₀ le_rfl, hR⟩

end Anderson3D.MomRun
