import Anderson3D.GapATileFail
import Anderson3D.ReplayDAG

/-!
# Part A, section 3: the Gronwall parameter condition is met by choosing `q` close to `1`

`GapA.tile_numFail_prob_of_prestate` keeps one parameter condition,
`scalarCwS C_pre P.c_r P.C_r P.c_A P.C_A * (22 + log C_tile) * P.w < P.d_col / 4`
("then `w` small enough for the weighted scalar recurrence").
For the buffered multiscale parameters `mkMultiscaleScaleParams`, `c_r, C_r, c_A, C_A` depend only
on the band `[a, b]`, `d_col` only on `N_c`, and `w = 1 - q`; none depends on `σ`.  Hence one
threshold `q₀ < 1` works for every `q ∈ [q₀, 1)` and every admissible `σ`.
-/

namespace Anderson3D.GapA

open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.Multiscale
open Anderson3D.OrdinaryTile
open AndersonTools

noncomputable section

/-- Elementary: `C (1 - q) < d / 4` once `q ≥ max (7/8) (1 - d / (8 max C 1))`. -/
lemma exists_q_lt_of_const (C d : ℝ) (hd : 0 < d) :
    ∃ q₀ : ℝ, 3 / 4 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ ≤ q → q < 1 → C * (1 - q) < d / 4 := by
  set M := max C 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := by linarith
  have hCM : C ≤ M := le_max_left _ _
  refine ⟨max (7 / 8) (1 - d / (8 * M)), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (by have : 0 < d / (8 * M) := by positivity
                             linarith), ?_⟩
  intro q hq hq1
  have h1q : 0 < 1 - q := by linarith
  have hq' : 1 - d / (8 * M) ≤ q := (le_max_right _ _).trans hq
  have h2 : 1 - q ≤ d / (8 * M) := by linarith
  calc C * (1 - q) ≤ M * (1 - q) := mul_le_mul_of_nonneg_right hCM h1q.le
    _ ≤ M * (d / (8 * M)) := mul_le_mul_of_nonneg_left h2 hM0.le
    _ = d / 8 := by field_simp
    _ < d / 4 := by linarith

/-- **σ-uniform Gronwall condition for `mkMultiscaleScaleParams`.** -/
theorem mkMultiscale_gronwall {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (Nc : ℕ) (hNc : 1 ≤ Nc) (C_pre C_tile : ℝ) :
    ∃ q₀ : ℝ, 3 / 4 < q₀ ∧ q₀ < 1 ∧
      ∀ (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1), q₀ ≤ q →
      ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b),
        let P := mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt
        scalarCwS C_pre P.c_r P.C_r P.c_A P.C_A * (22 + Real.log C_tile) * P.w < P.d_col / 4 := by
  let δ : ℝ := bandDelta (bandU a b) (bandV a b)
  let C : ℝ := scalarCwS C_pre (stage0mR δ / 2) (4 * stage0MR) (1 / 2) 2 * (22 + Real.log C_tile)
  let d : ℝ := min (1 / (10 : ℝ) ^ 27) (Freedman.etaPar / (100 * (Nc : ℝ))) / 2
  have hNcR : (0 : ℝ) < (Nc : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd : 0 < d :=
    div_pos (lt_min (by positivity) (div_pos Freedman.etaPar_pos (mul_pos (by norm_num) hNcR)))
      (by norm_num)
  obtain ⟨q₀, hq₀_lo, hq₀_lt, hq₀⟩ := exists_q_lt_of_const C d hd
  refine ⟨q₀, hq₀_lo, hq₀_lt, ?_⟩
  intro q hq_lo hq_lt1 hq σ hσ0 hσ_lt
  have := hq₀ q hq hq_lt1
  exact this

end

end Anderson3D.GapA
