import Anderson3D.StageState

/-!
# Part A, uniform thresholds: the `σ`-free fields of `ScaleParams`

The thresholds and constants of the single-tile theorems are functions of the fields recorded
here.  None of these fields depends on `σ` for `mkMultiscaleScaleParams`.
-/

namespace Anderson3D.GapAUniform

open Anderson3D.StageState

noncomputable section

/-- The fields of `ScaleParams` which enter the thresholds. -/
structure Fld where
  c_r : ℝ
  C_r : ℝ
  c_A : ℝ
  C_A : ℝ
  q : ℝ
  d_col : ℝ

/-- The field record of `P`. -/
def fld (P : ScaleParams) : Fld := ⟨P.c_r, P.C_r, P.c_A, P.C_A, P.q, P.d_col⟩

/-- `w = 1 - q`, as for `ScaleParams.w`. -/
def Fld.w (xF : Fld) : ℝ := 1 - xF.q

end

end Anderson3D.GapAUniform
