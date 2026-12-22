import Anderson3D.GapARetryRecLast
import Anderson3D.GapAJoinEnergySched
import Anderson3D.GapAPreRecords

/-!
# Part A, form records at one stage

* **`exists_stageRecords`**: `GapAPre.StageRecords` for the constants of `P₀`, with `C_L = recStepC P₀ 327`
  and one clock chosen before `σ`, the horizon and the run.
-/

namespace Anderson3D.OrdinaryTile.GapARetry

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapA.Exec
open Anderson3D.GapALegal hiding SiteOK
open Anderson3D.GapALegalForm Anderson3D.GapAL Anderson3D.GapAJoin Anderson3D.GapA.Sched
open Anderson3D.OrdinaryTile.GapAPre Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapBIn
open Anderson3D.Multiscale AndersonTools
open Anderson3D.GapAUniform (fld Fld)

noncomputable section

/-- **Energy records at one stage**, with a clock and a constant fixed before `σ`. -/
theorem exists_stageRecords (P₀ : ScaleParams) (hsp₀ : 0 ≤ P₀.C_sp) (B₀ : ℕ) {A_pass : ℝ}
    (hA0 : 0 ≤ A_pass) (C_pre : ℝ) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ StageRecords P₀ B₀ A_pass C_pre (recStepC P₀ 327) t₁ := by
  obtain ⟨u₁, p₁, h₁⟩ := exists_steps_of_blocks P₀ B₀ hA0 (rowCD_nn P₀) (C₀ := 327) (by norm_num)
  obtain ⟨u₂, p₂, h₂⟩ := GapAJoin.exists_finBlocks P₀ B₀ hA0 (rowCD_nn P₀) hsp₀
  obtain ⟨u₃, p₃, h₃⟩ := exists_lastBlocks P₀ hsp₀ hA0 (rowCD_nn P₀) C_pre B₀
  refine ⟨min u₁ (min u₂ u₃), lt_min p₁ (lt_min p₂ p₃), ?_⟩
  intro P H e1 e2 e3 e4 e5 e6 e7 _ e9 e10 PrivCoord _ _ PrivVal _ _ P_priv I pSite F signOf s ω d st0 R₀ Rv η
    hC hCD _ hCsp ηs τ τ' hz c e hB ht hS j hj hsb
  have eq : P.q = P₀.q := by unfold ScaleParams.w at e9; linarith
  have hP : fld P = fld P₀ := by unfold fld; rw [e1, e2, e3, e4, eq, e7]
  have hbef := GapAPre.beforeIn_of_sound hS hsb
  have eCD : rowCD P = rowCD P₀ := by unfold rowCD cShift GapAPre.cAux; rw [e2, e4]
  have hf := h₂ P e1 e2 e3 e4 e5 e6 e9 (rowCD P) hCD eCD H PrivCoord PrivVal P_priv I pSite F signOf s ω d st0
    ηs τ τ' hz R₀ Rv η hC hCsp j hj.le hB (ht.trans ((min_le_right _ _).trans (min_le_left _ _))) hS.stage hbef
  obtain ⟨l₁, l₂⟩ := h₃ P hP e5 e6 (rowCD P) hCD eCD H PrivCoord PrivVal P_priv I pSite F signOf s ω d st0 R₀
    Rv η hC hCsp ηs τ τ' hz j hj hB (ht.trans ((min_le_right _ _).trans (min_le_right _ _))) hS.stage hbef
  exact ⟨h₁ P hP e5 e10 (rowCD P) hCD eCD H PrivCoord PrivVal P_priv I pSite F signOf s ω d st0 ηs hC j hj
      false _ _ C_pre hB (ht.trans (min_le_left _ _)) hS.stage.legal hS.stage.stage hf l₁,
    h₁ P hP e5 e10 (rowCD P) hCD eCD H PrivCoord PrivVal P_priv I pSite F signOf s ω d st0 ηs hC j hj
      true _ _ C_pre hB (ht.trans (min_le_left _ _)) hS.stage.legal hS.stage.stage hf l₂⟩

end

end Anderson3D.OrdinaryTile.GapARetry
