import Anderson3D.GapAUniform
import Anderson3D.GapAUniformInput

/-!
# Part A, uniform thresholds: `σ`-uniform, conditional and mass-aware tile thresholds

`UniformTileThresholdsM` replaces `GapA.UniformTileThresholds`.  One pair `t_star, lam_star`
serves all admissible `σ`, all tiles, and all `FeedFam` instances, that is all sets of processed
sites and all entering mass maps.  All names (`tileP`, `runTilePrefix`,
`initTileExecState`, `tileNumFailEvent`) are those of `GapACond`.

* `uniformTileThresholdsM_of_gronwall`: it holds under the Gronwall condition on `q`.
* `exists_q_uniformTileThresholdsM`: it holds for all `q` close to `1`.
* `uniformTileThresholdsM_small_sigma`: below one `σ_tile` the two thresholds are met by every
  tile of every horizon.
-/

namespace Anderson3D.OrdinaryTile.GapACond

open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.Multiscale
open Anderson3D.GapAUniform
open AndersonTools

noncomputable section

/-- **`σ`-uniform, conditional, mass-aware single-tile thresholds.** -/
def UniformTileThresholdsM {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc)
    (C_pre C_tile : ℝ) (B_cap : ℕ) (A_pass : ℝ) : Prop :=
  ∃ t_star lam_star : ℝ, 0 < t_star ∧ 0 < lam_star ∧
      ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b) [FeedFam]
        {H : HorizonConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt)}
        {s l : ℕ}
        (T : TileConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt) H s l)
        (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool),
        T.B_cap ≤ B_cap → T.C_tile = C_tile → 1 ≤ T.numSlots →
        T.t ≤ t_star → H.lam ≤ lam_star →
        (∀ k < T.numSlots, ∀ ω : TileOmega _ H T,
          (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
          TilePrestateCondP _ H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω)) →
        (∀ i ∈ T.Q_test, i ∈ (initTileExecState T st0 initSign).curSt.activeSet →
          TrialUpdates.weightedDefectS (tilePhysH T (initTileExecState T st0 initSign))
            (tileDiagU T (initTileExecState T st0 initSign)) i ≤ C_pre * T.M0) →
        (tileP T).eventProb (tileNumFailEvent T st0 initSign A_pass) ≤
          Real.exp (-((1 / 2 : ℝ) * T.t ^ (-(Freedman.kPar / 10))))

/-- The thresholds exist under the Gronwall condition on `q`. -/
theorem uniformTileThresholdsM_of_gronwall {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc)
    (C_pre C_tile : ℝ) (B_cap : ℕ) (A_pass : ℝ) (hB : 100 ≤ B_cap)
    (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) (hC_tile : 1 ≤ C_tile)
    (hGron : ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b),
      let P := mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt
      scalarCwS C_pre P.c_r P.C_r P.c_A P.C_A * (22 + Real.log C_tile) * P.w < P.d_col / 4) :
    UniformTileThresholdsM ha hab hb q hq_lo hq_lt1 Nc hNc C_pre C_tile B_cap A_pass := by
  have hth := stage0SigmaThresh_pos ha hab hb
  obtain ⟨t_star, lam_star, h1, _, h3, hmain⟩ :=
    tile_numFail_prob_of_fld
      (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc (stage0SigmaThresh a b / 2)
        (half_pos hth) (half_lt_self hth))
      B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile (hGron _ _ _)
  refine ⟨t_star, lam_star, h1, h3, ?_⟩
  intro σ hσ0 hσ_lt _ H s l T
  exact hmain (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt) rfl T

/-- For `q` close to `1` no condition is left; `q₀` depends only on `a, b, Nc, C_pre, C_tile`. -/
theorem exists_q_uniformTileThresholdsM {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (Nc : ℕ) (hNc : 1 ≤ Nc) (C_pre C_tile : ℝ) (hC_pre : 1 ≤ C_pre) (hC_tile : 1 ≤ C_tile) :
    ∃ q₀ : ℝ, 3 / 4 < q₀ ∧ q₀ < 1 ∧
      ∀ (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1), q₀ ≤ q →
      ∀ (B_cap : ℕ) (A_pass : ℝ), 100 ≤ B_cap → 1 ≤ A_pass →
        UniformTileThresholdsM ha hab hb q hq_lo hq_lt1 Nc hNc C_pre C_tile B_cap A_pass := by
  obtain ⟨q₀, h1, h2, h3⟩ := GapA.mkMultiscale_gronwall ha hab hb Nc hNc C_pre C_tile
  exact ⟨q₀, h1, h2, fun q hq_lo hq_lt1 hq B_cap A_pass hB hA =>
    uniformTileThresholdsM_of_gronwall ha hab hb q hq_lo hq_lt1 Nc hNc C_pre C_tile B_cap A_pass hB
      hC_pre hA hC_tile (h3 q hq_lo hq_lt1 hq)⟩

/-- Below one `σ_tile > 0` every tile of every horizon meets the two thresholds. -/
theorem uniformTileThresholdsM_small_sigma {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}
    {q : ℝ} {hq_lo : 3 / 4 < q} {hq_lt1 : q < 1} {Nc : ℕ} {hNc : 1 ≤ Nc}
    {C_pre C_tile : ℝ} {B_cap : ℕ} {A_pass : ℝ}
    (hU : UniformTileThresholdsM ha hab hb q hq_lo hq_lt1 Nc hNc C_pre C_tile B_cap A_pass) :
    ∃ σ_tile : ℝ, 0 < σ_tile ∧
      ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b), σ < σ_tile → ∀ [FeedFam]
        {H : HorizonConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt)}
        {s l : ℕ}
        (T : TileConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt) H s l)
        (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool),
        T.B_cap ≤ B_cap → T.C_tile = C_tile → 1 ≤ T.numSlots →
        (∀ k < T.numSlots, ∀ ω : TileOmega _ H T,
          (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
          TilePrestateCondP _ H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω)) →
        (∀ i ∈ T.Q_test, i ∈ (initTileExecState T st0 initSign).curSt.activeSet →
          TrialUpdates.weightedDefectS (tilePhysH T (initTileExecState T st0 initSign))
            (tileDiagU T (initTileExecState T st0 initSign)) i ≤ C_pre * T.M0) →
        (tileP T).eventProb (tileNumFailEvent T st0 initSign A_pass) ≤
          Real.exp (-((1 / 2 : ℝ) * T.t ^ (-(Freedman.kPar / 10)))) := by
  obtain ⟨t_star, lam_star, ht, hl, hmain⟩ := hU
  refine ⟨min (Real.sqrt t_star / 2) (lam_star / 2),
    lt_min (by positivity) (by positivity), ?_⟩
  intro σ hσ0 hσ_lt hσ _ H s l T st0 initSign h1 h2 h3 h4 h5
  have hσ1 : σ < Real.sqrt t_star / 2 := lt_of_lt_of_le hσ (min_le_left _ _)
  have hσ2 : σ < lam_star / 2 := lt_of_lt_of_le hσ (min_le_right _ _)
  have hPσ : (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt).σ = σ := rfl
  have hT : T.t ≤ t_star := by
    have hc := GapA.clock_le_four_sigma_sq H s
    rw [hPσ] at hc
    have h2σ : 2 * σ < Real.sqrt t_star := by linarith
    have hsq : (2 * σ) ^ 2 ≤ Real.sqrt t_star ^ 2 := pow_le_pow_left₀ (by linarith) h2σ.le 2
    rw [Real.sq_sqrt ht.le] at hsq
    change H.clock s ≤ t_star
    nlinarith
  have hL : H.lam ≤ lam_star := by
    have := H.lam_le_two_sigma
    rw [hPσ] at this
    linarith
  exact hmain σ hσ0 hσ_lt T st0 initSign h1 h2 h3 hT hL h4 h5

end

end Anderson3D.OrdinaryTile.GapACond
