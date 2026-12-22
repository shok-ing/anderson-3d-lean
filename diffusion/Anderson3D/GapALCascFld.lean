import Anderson3D.GapALCascSum
import Anderson3D.GapALCascForm
import Anderson3D.GapAUniformFld

/-!
# Part A, channel `L`: the cascade constants depend on `fld P` only
-/

namespace Anderson3D.GapALCasc

open Anderson3D Anderson3D.StageState Anderson3D.GapAL Anderson3D.GapAUniform
open AndersonTools

noncomputable section

/-- A quantity that depends on `fld P` only is a function of `fld P`. -/
lemma exists_fld_fun (K : ScaleParams → ℝ) (hK : ∀ P P₀ : ScaleParams, fld P = fld P₀ → K P = K P₀) :
    ∃ g : Fld → ℝ, ∀ P, g (fld P) = K P := by
  classical
  refine ⟨fun x => if h : ∃ P, fld P = x then K h.choose else 0, fun P => ?_⟩
  have h : ∃ Q, fld Q = fld P := ⟨P, rfl⟩
  dsimp only
  rw [dite_eq_left h]
  exact hK _ _ h.choose_spec

lemma cVarC_fld {P P₀ : ScaleParams} (h : fld P = fld P₀) (C_pre a b c d : ℝ) :
    cVarC P C_pre a b c d = cVarC P₀ C_pre a b c d := by
  have h1 : P.C_r = P₀.C_r := congrArg Fld.C_r h
  have h2 : P.c_r = P₀.c_r := congrArg Fld.c_r h
  have h3 : P.C_A = P₀.C_A := congrArg Fld.C_A h
  have h4 : P.q = P₀.q := congrArg Fld.q h
  have h5 : P.c_A = P₀.c_A := congrArg Fld.c_A h
  have h6 : P.w = P₀.w := congrArg Fld.w h
  unfold cVarC cCascV tileCascK cascCrow cascR cascKs cKB cPmin
  rw [h1, h2, h3, h4, h5, h6]

lemma cStepC_fld {P P₀ : ScaleParams} (h : fld P = fld P₀) (C_pre a b : ℝ) :
    cStepC P C_pre a b = cStepC P₀ C_pre a b := by
  have h1 : P.C_r = P₀.C_r := congrArg Fld.C_r h
  have h2 : P.c_r = P₀.c_r := congrArg Fld.c_r h
  have h3 : P.C_A = P₀.C_A := congrArg Fld.C_A h
  have h4 : P.q = P₀.q := congrArg Fld.q h
  have h5 : P.c_A = P₀.c_A := congrArg Fld.c_A h
  have h6 : P.w = P₀.w := congrArg Fld.w h
  unfold cStepC cSq cRow cKB cPm cPmin
  rw [h1, h2, h3, h4, h5, h6]

end

end Anderson3D.GapALCasc
