import Anderson3D.DiffuPath
import Anderson3D.DiffuDampDef

/-!
# Diffusion, analytic part: existence of the path matrices in the form `RunData.PathF`
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology ProbabilityTheory Anderson3D AndersonTools Anderson3D.Operator TrialUpdates
open Anderson3D.TraceBridge AndersonTools.Traces
open scoped BigOperators ComplexConjugate Matrix ENNReal

namespace RunData

variable {σ u v : ℝ} {R : RunData σ u v} {c C θ : ℝ} {e δ : ℕ → ℝ}

/-- **Path matrices exist** for retained pairs over the window. -/
theorem exists_path (h : R.Ctx c C θ e δ) (hw : ∀ n, ∀ z ∈ R.S n, z.2 ∈ Ioo u v) : ∃ A Lm K, R.PathF A Lm K := by
  refine ⟨R.pathA, R.pathB, pathK σ u v, ⟨pathA_loc h hw, pathA_act, fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_, fun r r' hr => ?_, fun r => ?_⟩⟩
  · refine Eventually.of_forall fun n z _ => (Eq.trans ?_ (pathY_eq r n z.1 z.2))
    unfold YJ pathY projMat
    ext x y
    simp only [Matrix.diagonal_apply]
  · exact Eventually.of_forall fun n z hz =>
      ⟨(pathA_norm r n z.1 (hw n z hz)).1, (pathA_norm r n z.1 (hw n z hz)).2, (pathB_norm r n z.1 (hw n z hz)).1, (pathB_norm r n z.1 (hw n z hz)).2⟩
  · exact Eventually.of_forall fun n z _ x y => Complex.conj_eq_iff_im.2 (pathA_real r n z.1 z.2 x y)
  · exact Eventually.of_forall fun n z _ x hx y => pathA_row r n z.1 z.2 hx y
  · exact Eventually.of_forall fun n z _ x hx y => pathA_stable hr n z.1 z.2 hx y
  · exact Eventually.of_forall fun n z _ x hx y => pathA_active r n z.1 z.2 hx y

end RunData

end Anderson3D.Diffu
