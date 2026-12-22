import Anderson3D.GapAOrdFail
import Anderson3D.GapAConsts

/-!
# Part A, section 5: σ-uniform tile thresholds (named input) and their wiring

`GapA.tile_numFail_prob_of_prestate` gives thresholds `t_star, lam_star` by an existential for each
fixed `P : ScaleParams`.  Since `P` carries `σ` as a field, this does not by itself give thresholds
that are uniform over `P = mkMultiscaleScaleParams … σ …` for `σ ∈ (0, σ_exec)`, which the uniform
replay family needs (`H.clock 0 = λ_m² ≤ 4σ²` must sit below `t_star` for all small `σ`).

`GapA.UniformTileThresholds …` is the precise named input: one pair `t_star, lam_star > 0` serving
the conclusion of `tile_numFail_prob_of_prestate` simultaneously for every admissible `σ`.
It does not contain any downstream conclusion; it is a single-tile statement.

**Dependence on `σ`.** The proofs of `tile_scalar_channels_of_prestate`,
`GapAFix.tile_matrix_channels_of_prestate`, their private helper `exists_tileStepSmallParams`, and
`single_tile_numerical_fail_prob_of_channel_bounds` choose their thresholds from expressions in
`B_cap, C_pre, A_pass, C_tile` and the fields `P.c_r, P.C_r, P.c_A, P.C_A, P.q, P.w, P.d_col`; for
`mkMultiscaleScaleParams` none of these depends on `σ` (`c_r = stage0mR δ / 2`, `C_r = 4·stage0MR`,
`c_A = 1/2`, `C_A = 2` with `δ` the band margin, `d_col` a function of `N_c`, `w = 1 - q`).
The dependence on `σ` is only through the tile objects themselves (`TileConfig P H`,
`runTilePrefix`, `lambdaSq P.σ …`), over which those statements are universally quantified.

**Where it is proved.** The final proof uses the mass-aware version `UniformTileThresholdsM` of
`GapAUniformWire`. It is proved there: `uniformTileThresholdsM_of_gronwall` (under the Gronwall
condition on `q`) and `exists_q_uniformTileThresholdsM` (for all `q` close to `1`). The definition
below is the version for tiles whose sites all have mass `1`.

**Wiring.** `uniformTileThresholds_small_sigma` converts the input into a single `σ_tile > 0` below
which every stage-`s` tile of every horizon meets the thresholds (`H.clock s ≤ 4σ²`,
`H.lam ≤ 2σ`), and `htile_of_uniform` produces the `OrdFailReplay.htile` field for whole cell
families.
-/

namespace Anderson3D.GapA

open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.Multiscale
open Anderson3D.OrdinaryTile
open AndersonTools

noncomputable section

/-- **Named input: σ-uniform single-tile thresholds.** -/
def UniformTileThresholds {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc)
    (C_pre C_tile : ℝ) (B_cap : ℕ) (A_pass : ℝ) : Prop :=
  ∃ t_star lam_star : ℝ, 0 < t_star ∧ 0 < lam_star ∧
    ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b)
      {H : HorizonConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt)}
      {s l : ℕ}
      (T : TileConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt) H s l)
      (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool),
      T.B_cap ≤ B_cap → T.C_tile = C_tile → 1 ≤ T.numSlots →
      T.t ≤ t_star → H.lam ≤ lam_star →
      (∀ k < T.numSlots, ∀ ω : TileOmega _ H T,
        (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
        TilePrestateCond _ H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω)) →
      (∀ i ∈ T.Q_test, i ∈ (initTileExecState T st0 initSign).curSt.activeSet →
        TrialUpdates.weightedDefectS (tilePhysH T (initTileExecState T st0 initSign))
          (tileDiagU T (initTileExecState T st0 initSign)) i ≤ C_pre * T.M0) →
      (tileP T).eventProb (tileNumFailEvent T st0 initSign A_pass) ≤
        Real.exp (-((1 / 2 : ℝ) * T.t ^ (-(Freedman.kPar / 10))))

/-- Every stage clock is at most `4σ²`. -/
lemma clock_le_four_sigma_sq {P : ScaleParams} (H : HorizonConfig P) (j : ℕ) :
    H.clock j ≤ 4 * P.σ ^ 2 := by
  have hlam := H.lam_le_two_sigma
  have hlam0 : 0 ≤ H.lam := Real.sqrt_nonneg _
  have hsq : H.lam ^ 2 ≤ (2 * P.σ) ^ 2 := pow_le_pow_left₀ hlam0 hlam 2
  have hqj : P.q ^ j ≤ 1 := pow_le_one₀ P.hq0.le P.hq_lt1.le
  have hc : H.clock j = Replay.lambdaSq P.σ P.q H.m * P.q ^ j := rfl
  rw [hc, ← H.lam_sq]
  have h2 : H.lam ^ 2 * P.q ^ j ≤ H.lam ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg H.lam) hqj
  nlinarith

/-- **Wiring: one `σ_tile` for all horizons and stages.** Below `σ_tile`, every stage-`s` tile of
every horizon meets the uniform thresholds, so only the prestate conditions remain. -/
theorem uniformTileThresholds_small_sigma {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}
    {q : ℝ} {hq_lo : 3 / 4 < q} {hq_lt1 : q < 1} {Nc : ℕ} {hNc : 1 ≤ Nc}
    {C_pre C_tile : ℝ} {B_cap : ℕ} {A_pass : ℝ}
    (hU : UniformTileThresholds ha hab hb q hq_lo hq_lt1 Nc hNc C_pre C_tile B_cap A_pass) :
    ∃ σ_tile : ℝ, 0 < σ_tile ∧
      ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b), σ < σ_tile →
      ∀ {H : HorizonConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt)}
        {s l : ℕ}
        (T : TileConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt) H s l)
        (st0 : GlobalStageState H.L) (initSign : Torus3D H.L → Bool),
        T.B_cap ≤ B_cap → T.C_tile = C_tile → 1 ≤ T.numSlots →
        (∀ k < T.numSlots, ∀ ω : TileOmega _ H T,
          (runTilePrefix T st0 initSign A_pass k ω).stopped = false →
          TilePrestateCond _ H T A_pass C_pre (runTilePrefix T st0 initSign A_pass k ω)) →
        (∀ i ∈ T.Q_test, i ∈ (initTileExecState T st0 initSign).curSt.activeSet →
          TrialUpdates.weightedDefectS (tilePhysH T (initTileExecState T st0 initSign))
            (tileDiagU T (initTileExecState T st0 initSign)) i ≤ C_pre * T.M0) →
        (tileP T).eventProb (tileNumFailEvent T st0 initSign A_pass) ≤
          Real.exp (-((1 / 2 : ℝ) * T.t ^ (-(Freedman.kPar / 10)))) := by
  obtain ⟨t_star, lam_star, ht, hl, hmain⟩ := hU
  refine ⟨min (Real.sqrt t_star / 2) (lam_star / 2),
    lt_min (by positivity) (by positivity), ?_⟩
  intro σ hσ0 hσ_lt hσ H s l T st0 initSign h1 h2 h3 h4 h5
  have hσ1 : σ < Real.sqrt t_star / 2 := lt_of_lt_of_le hσ (min_le_left _ _)
  have hσ2 : σ < lam_star / 2 := lt_of_lt_of_le hσ (min_le_right _ _)
  have hPσ : (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt).σ = σ := rfl
  have hT : T.t ≤ t_star := by
    have hc := clock_le_four_sigma_sq H s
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

/-- **`OrdFailReplay.htile` for a whole cell family from the uniform input** (below `σ_tile`). -/
theorem htile_of_uniform {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}
    {q : ℝ} {hq_lo : 3 / 4 < q} {hq_lt1 : q < 1} {Nc : ℕ} {hNc : 1 ≤ Nc}
    {C_pre C_tile : ℝ} {B_cap : ℕ} {A_pass : ℝ}
    (hU : UniformTileThresholds ha hab hb q hq_lo hq_lt1 Nc hNc C_pre C_tile B_cap A_pass) :
    ∃ σ_tile : ℝ, 0 < σ_tile ∧
      ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b), σ < σ_tile →
      ∀ (H : HorizonConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt))
        (s : ℕ) {α : Type} (A : Finset α) (l : α → ℕ)
        (T : ∀ a, TileConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt)
          H s (l a))
        (st0 : α → GlobalStageState H.L) (initSign : α → Torus3D H.L → Bool),
        (∀ a ∈ A, (T a).B_cap ≤ B_cap ∧ (T a).C_tile = C_tile ∧ 1 ≤ (T a).numSlots ∧
          (∀ k < (T a).numSlots, ∀ ω : TileOmega _ H (T a),
            (runTilePrefix (T a) (st0 a) (initSign a) A_pass k ω).stopped = false →
            TilePrestateCond _ H (T a) A_pass C_pre
              (runTilePrefix (T a) (st0 a) (initSign a) A_pass k ω)) ∧
          (∀ i ∈ (T a).Q_test, i ∈ (initTileExecState (T a) (st0 a) (initSign a)).curSt.activeSet →
            TrialUpdates.weightedDefectS (tilePhysH (T a) (initTileExecState (T a) (st0 a) (initSign a)))
              (tileDiagU (T a) (initTileExecState (T a) (st0 a) (initSign a))) i ≤ C_pre * (T a).M0)) →
        ∀ a ∈ A,
          (tileP (T a)).eventProb (tileNumFailEvent (T a) (st0 a) (initSign a) A_pass) ≤
            Real.exp (-((1 / 2 : ℝ) * (T a).t ^ (-(Freedman.kPar / 10)))) := by
  obtain ⟨σ_tile, hpos, hmain⟩ := uniformTileThresholds_small_sigma hU
  refine ⟨σ_tile, hpos, ?_⟩
  intro σ hσ0 hσ_lt hσ H s α A l T st0 initSign hcond a ha'
  obtain ⟨h1, h2, h3, h4, h5⟩ := hcond a ha'
  exact hmain σ hσ0 hσ_lt hσ (T a) (st0 a) (initSign a) h1 h2 h3 h4 h5

end

end Anderson3D.GapA
