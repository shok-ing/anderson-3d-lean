import Anderson3D.GapAPassRun
import Anderson3D.GapALRec
import Anderson3D.GapAExec2Tile

/-!
# Part A: failure event with the second Laplacian record, and the passive set from the entry data

* `trialFailK`: `tileNumFailEventK` together with the second Laplacian record `GapAL.recLN` at the
  inner level `1/20`, for the run over `K`. `GapLoc.trialFailM` is the case `K = T.K_0`.
* `mem_passSet_iff`: the passive set in terms of the entry data `preSiteM` (after the preconversion).
-/

namespace Anderson3D.OrdinaryTile

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

open Classical in
/-- Numerical failure event over `K`, including the second Laplacian record at the inner level. -/
def trialFailK (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) : Finset (TileOmega P H T) :=
  tileNumFailEventK T K st0 mass0 initSign A_pass ∪ Finset.univ.filter fun ω =>
    ∃ k ≤ T.numSlots, (1 / 20 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤
      ‖GapAL.recLN T (runTilePrefixK T K st0 mass0 initSign A_pass k ω)‖

/-- A site of the cascade box is in the passive set iff its entry data are not terminal; the
preconversion does not change this. -/
theorem mem_passSet_iff (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (i : Torus3D H.L) :
    i ∈ passSet T st0 ↔ i ∈ T.K_0 ∧ (GapA.Exec.preSiteM T st0 mass0 i).kind ≠ .terminal := by
  have h : (GapA.Exec.preSiteM T st0 mass0 i).kind = .terminal ↔ (st0.site i).kind = .terminal :=
    preconvertStateM_kind_terminal T.t st0 mass0 (T.preconvSet st0) i
  rw [passSet, Finset.mem_inter, GlobalStageState.activeSet, Finset.mem_filter, ne_eq, ne_eq, h]
  simp

/-- `PassiveOn` over the passive set, written with the entry data. -/
theorem passiveOn_passSet_iff {T : TileConfig P H s l} (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (A_pass : ℝ) (st : TileExecState P H T) :
    PassiveOn (passSet T st0) A_pass st ↔
      ∀ i ∈ T.K_0, (GapA.Exec.preSiteM T st0 mass0 i).kind ≠ .terminal →
        ∀ j ∈ T.K_0, (GapA.Exec.preSiteM T st0 mass0 j).kind ≠ .terminal →
          ‖st.fullG i j‖ ≤ 2 * A_pass ∧
          ((i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet) →
            torusSpatialWeight H.L i j * ‖st.fullG i j‖ ≤ 2 * A_pass) :=
  ⟨fun h i hi hi' j hj hj' => h i ((mem_passSet_iff T st0 mass0 i).mpr ⟨hi, hi'⟩) j
      ((mem_passSet_iff T st0 mass0 j).mpr ⟨hj, hj'⟩),
    fun h i hi j hj =>
      have h1 := (mem_passSet_iff T st0 mass0 i).mp hi
      have h2 := (mem_passSet_iff T st0 mass0 j).mp hj
      h i h1.1 h1.2 j h2.1 h2.2⟩

end

end Anderson3D.OrdinaryTile
