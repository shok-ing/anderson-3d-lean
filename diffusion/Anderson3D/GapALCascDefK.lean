import Anderson3D.GapALStepK
import Anderson3D.GapAUniformFld

/-!
# Part A, channel `L`: statement of the uniform cascade bounds for the run over a passive set

`CascUnif`: the three cascade bounds `CascBd` at every unstopped state that satisfies the prestate
condition and the broad comparison, with constants and thresholds that are functions of `fld P`.
`CascUnifS`: the same for `KP T = passSet T st0`, from `TilePrestateCondKS` only
(`CascUnif.toS`), since the sites of the cascade box active along the run lie in `passSet T st0`.
-/

namespace Anderson3D.OrdinaryTile.GapAPass

open Anderson3D Anderson3D.StageState Anderson3D.GapAL Anderson3D.GapAUniform
open AndersonTools

noncomputable section

/-- **Uniform cascade bounds.** -/
def CascUnif (B_cap : ℕ) (C_pre A_pass C_tile : ℝ) : Prop :=
  ∃ gV gD gS gt gl : Fld → ℝ, ∀ P : ScaleParams,
    (0 < gV (fld P) ∧ 0 < gD (fld P) ∧ 0 < gS (fld P) ∧ 0 < gt (fld P) ∧ 0 < gl (fld P)) ∧
    ∀ [PassFam] {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
      (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool),
      T.B_cap ≤ B_cap → T.C_tile = C_tile → 1 ≤ T.numSlots → T.t ≤ gt (fld P) → H.lam ≤ gl (fld P) →
      ∀ (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T)
        (hns : (runTilePrefix T st0 initSign A_pass k ω).stopped = false),
        TilePrestateCondKI P H T (KP T) A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω) →
        BroadN T C_pre (runTilePrefix T st0 initSign A_pass k ω) →
        CascBd T st0 initSign A_pass k hk ω hns (gV (fld P)) (gD (fld P)) (gS (fld P))

/-- Uniform cascade bounds for the passive set `passSet T st0`, from `TilePrestateCondKS`. -/
def CascUnifS (B_cap : ℕ) (C_pre A_pass C_tile : ℝ) : Prop :=
  ∃ gV gD gS gt gl : Fld → ℝ, ∀ P : ScaleParams,
    (0 < gV (fld P) ∧ 0 < gD (fld P) ∧ 0 < gS (fld P) ∧ 0 < gt (fld P) ∧ 0 < gl (fld P)) ∧
    ∀ [PassFam] {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
      (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool), KP T = passSet T st0 →
      T.B_cap ≤ B_cap → T.C_tile = C_tile → 1 ≤ T.numSlots → T.t ≤ gt (fld P) → H.lam ≤ gl (fld P) →
      ∀ (k : ℕ) (hk : k < T.numSlots) (ω : TileOmega P H T)
        (hns : (runTilePrefix T st0 initSign A_pass k ω).stopped = false),
        TilePrestateCondKS P H T (passSet T st0) A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω) →
        BroadN T C_pre (runTilePrefix T st0 initSign A_pass k ω) →
        CascBd T st0 initSign A_pass k hk ω hns (gV (fld P)) (gD (fld P)) (gS (fld P))

theorem CascUnif.toS {B_cap : ℕ} {C_pre A_pass C_tile : ℝ} (h : CascUnif B_cap C_pre A_pass C_tile) :
    CascUnifS B_cap C_pre A_pass C_tile := by
  obtain ⟨gV, gD, gS, gt, gl, h⟩ := h
  refine ⟨gV, gD, gS, gt, gl, fun P => ⟨(h P).1, ?_⟩⟩
  intro F H s l T st0 initSign hK h1 h2 h3 h4 h5 k hk ω hns hpre hbr
  refine (h P).2 T st0 initSign h1 h2 h3 h4 h5 k hk ω hns ?_ hbr
  rw [hK]
  exact ⟨hpre, runTilePrefixK_active_sub_passSet T st0 (F.mass T) initSign A_pass ω k⟩

end

end Anderson3D.OrdinaryTile.GapAPass
