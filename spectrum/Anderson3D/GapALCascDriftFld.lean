import Anderson3D.GapALCascFld
import Anderson3D.GapALDriftCasc

/-!
# Part A, channel `L`: the constant of the cascade drift depends on `fld P` only
-/

namespace Anderson3D.GapALCasc

open Anderson3D Anderson3D.StageState Anderson3D.GapAL Anderson3D.GapAUniform
open AndersonTools

noncomputable section

lemma cDriftC_fld {P P₀ : ScaleParams} (h : fld P = fld P₀) (C_pre a b : ℝ) :
    cDriftC P C_pre a b = cDriftC P₀ C_pre a b := by
  have h1 : P.C_r = P₀.C_r := congrArg Fld.C_r h
  have h2 : P.c_r = P₀.c_r := congrArg Fld.c_r h
  have h3 : P.C_A = P₀.C_A := congrArg Fld.C_A h
  have h4 : P.q = P₀.q := congrArg Fld.q h
  have h5 : P.c_A = P₀.c_A := congrArg Fld.c_A h
  have h6 : P.w = P₀.w := congrArg Fld.w h
  unfold cDriftC cErr cSchK cT cRow cKB cPm cPmin
  rw [h1, h2, h3, h4, h5, h6]

end

end Anderson3D.GapALCasc
