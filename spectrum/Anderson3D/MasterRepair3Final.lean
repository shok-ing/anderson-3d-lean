import Anderson3D.GapARetryRecStage
import Anderson3D.GapALegalRowEnergy

/-!
# The target theorem without hypotheses

* **`anderson3d_pure_AC_final`**: for `-6 < a ≤ b < 6` there is `σ₀ > 0` such that for `0 < σ < σ₀`,
  almost surely, the spectral measures have no singular part on an open interval around `[a, b]`, and
  every open subinterval has positive mass. The conclusion is that of
  `Multiscale.anderson3d_pure_AC_of_stage_replay_inputs`.

Constants: `CH = 1`, `Cin = 2 stage0Csp`, `C_pre = cPre4 a b CH Cin`.
-/

namespace Anderson3D.FullAssemblyRepaired3

open MeasureTheory
open Anderson3D Anderson3D.StageState Anderson3D.Operator Anderson3D.Stage0Discharge
open Anderson3D.Multiscale Anderson3D.GapA.Exec Anderson3D.GapALegal Anderson3D.GapLoc
open AndersonTools
open Anderson3D.OrdinaryTile.GapARetry (recStepC_pos exists_stageRecords)

noncomputable section

/-- **Pure absolutely continuous spectrum at small disorder**, for every `[a, b] ⊆ (-6, 6)`. -/
theorem anderson3d_pure_AC_final {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ σ : ℝ, 0 < σ → σ < σ₀ →
        ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧
          ∀ᵐ ω ∂bernoulliMeasure3D,
            (∀ x : Site3D, (spectralMeasure σ ω x).singularPart volume (Set.Ioo u v) = 0) ∧
            (∀ c d : ℝ, u ≤ c → c < d → d ≤ v →
              ∃ x : Site3D, 0 < spectralMeasure σ ω x (Set.Ioo c d)) := by
  have h0 : (0 : ℝ) ≤ 2 * stage0Csp := mul_nonneg zero_le_two stage0Csp_nn
  refine anderson3d_pure_AC_of_stage ha hab hb le_rfl le_rfl le_rfl (fun q hq_lo hq_lt1 => ?_)
    (energyThm ha hab hb 1 _ le_rfl)
  obtain ⟨t₁, h1, h2⟩ := exists_stageRecords (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) h0
    Freedman.BPar (zero_le_one.trans (aPass3_ge_one h0)) (cPre4 a b 1 (2 * stage0Csp))
  exact ⟨_, t₁, recStepC_pos _ (by norm_num), h1, h2⟩

end

end Anderson3D.FullAssemblyRepaired3
