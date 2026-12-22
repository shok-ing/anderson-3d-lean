import Anderson3D.GapALegalFormRow

/-!
# Part A, O1: the row bound of a finished tile

`tile_row_bound_outer`: under the outer bounds of a trial (`GapLoc.OuterBound`, what an accepted
decision guarantees) and the entry data of `trialCaps_of_outer`, the rows of the tile weights change by
at most `rowRho` with `u` of size `2 t^s` plus an exponentially small term.

## Size of the terms of the form error

`t` is the clock, `s = sPar`, `a = aStarPar`, `formClk t = t^(a/2)`; `t^s <= formClk t` is
`GapAJoin.lag_le_formClk`.  Constants for `rowK`, `rowR` (`GapALegalRowConst`): `K.c = c0 t`,
`K.M_A`, `K.C_ρ`, `K.B_D` constant, `K.N = CT t^-40`, `R.Λ <= C (t^s + t)` up to a tail, `R.e <= t^10`.

**Large constants.**  `K.g = 2 / K.c * exp (K.c * K.b / 24)` with `K.c * K.b = C t^(-3/100)`: it is
larger than every power of `1 / t`.  The same holds for `c.g`, `c.cG`, `c.κ` of `farK`.  They may occur
only next to an exponential factor; `ExpG.tail` then gives any power of `t`, since they are at most
`C exp (a / t)`.

| term of the error of one tile            | size               | size proved in                          |
|------------------------------------------|--------------------|-----------------------------------------|
| local form `650 * 1/2 * t^(a/2)`         | `t^(a/2)`          | `GapAJoin.trial_block` (explicit)       |
| rows of the current tile, `rowRho`       | `<= ε t^(a/2)`     | `exists_rowRho_form`                    |
| rows of a finished tile, `rowRho`        | `<= ε t^(a/2)`     | `exists_rowRho_outer`                   |
| change of the lag, finished tile, `outerU` | `<= 3 t^a`       | `exists_outerU_small`                   |
| far part, all steps and tiles, `farTot`  | `<= C t^(a/2)`     | `GapBIn.exists_farTot_small`, any `C > 0` |
| preconversion, `4 Cp^2 D`, `D = convD`   | `t`                | step inside `GapBIn.exists_kernel_small`; no own lemma |

`ε` is any positive number; each bound holds below one clock `t₀` which depends on the constants only.
The terms of the rows, the local form and the preconversion are multiplied by the split energy of the one
tile, so their sum over tiles costs the overlap factor.  The far part is summed by `GapBIn.far_tiles_sum`:
the number of tiles and the volume do not occur, the tiles enter through the overlap `M_ov` at a site and
the pairs of sites through exponential weights in their distance (`Zsum`, `expB`).
-/

namespace Anderson3D.GapALegalForm

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapA.Exec
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK
open AndersonTools TrialUpdates

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {K : RowConst} {R : RunConst} {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ}
  {σ₀ : Torus3D H.L → Bool} {A_pass : ℝ} {ω : TileOmega P H T}

/-- Change of the lags during a finished tile; `R₁` is the distance from `K_0` to the complement of
`Q_test`. -/
def outerU (c : FarConst) (t R₁ : ℝ) (n NK : ℕ) : ℝ :=
  2 * t ^ Freedman.sPar + n * (c.C_A * (c.cG * (NK * Real.exp (-(c.ν * R₁))) ^ 2))

/-- Lags after the preconversion. -/
lemma lag_init (hE : EntryOK K R T.t st0 mass0) :
    ∀ x ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)).act,
      ‖(ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)).U x‖ ≤ R.Λ + R.convErrU K := by
  intro x hx
  have h0 : runTileFreeM T st0 mass0 σ₀ A_pass 0 ω = initTileExecStateM T st0 mass0 σ₀ := rfl
  rw [h0] at hx ⊢
  have hconv := init_convStep hE σ₀
  rw [hconv.act_eq] at hx
  have hMM : ∀ i ∈ (ofAcc T.t st0 mass0).act, i ∈ st0.activeSet := fun i hi => by
    rwa [show (ofAcc T.t st0 mass0).act = _ from ofAcc_act _ _ _] at hi
  have h1 := hconv.lag (fun k hk => hE.lag_le k (hMM k hk)) hx
  have h2 := hE.lag_le x (hMM x hx)
  unfold RunConst.convErrU
  linarith

/-- **The row bound of a finished tile.** -/
theorem tile_row_bound_outer {Rv η ρ₁ : ℝ} (hρ : ρ₁ < 1) (hL : 3 ≤ H.L)
    (hLb : 4 * (Nat.ceil (2 * K.b) + 2) + 2 < H.L) (hA : 1 ≤ A_pass)
    (hg : max R.g (R.W₀ / R.m) ≤ A_pass) (hcs : CoordSmall P H η) (hF : TrialFits K R T A_pass Rv η)
    (hE : EntryOK K R T.t st0 mass0) (hS : EntrySites T Rv η (P.C_A + 2) σ₀ st0 mass0)
    (hout : GapLoc.OuterBound T A_pass fun k => runTileFreeM T st0 mass0 σ₀ A_pass k ω)
    (htwo : ∀ v ∈ st0.activeSet, mass0 v = 1 ∨ mass0 v = P.q) {T' : Finset (Torus3D H.L)}
    (hT' : ∀ k ≤ T.numSlots, (runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.activeSetᶜ ⊆ T')
    (hmetric : ∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 - K.b ≤
      ResetGeom.collapsedDist H.L T' x y) {R₀ R₁ : ℝ}
    (hR : ∀ x, x ∉ T.Q_0 → ∀ z ∈ T.K_0, R₀ ≤ dR x z)
    (hR₁ : ∀ x, x ∉ T.Q_test → ∀ z ∈ T.K_0, R₁ ≤ dR x z) :
    ∀ j ≤ T.numSlots, ∀ a, 0 < tilePortMass2 T (runTileFreeM T st0 mass0 σ₀ A_pass j ω) a →
      portSite T a ∉ T.slotList →
      |tileRow T (runTileFreeM T st0 mass0 σ₀ A_pass j ω) a -
        tileRow T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω) a| ≤
          rowRho (farK K A_pass (by linarith) ρ₁ hρ) T.t
            (outerU (farK K A_pass (by linarith) ρ₁ hρ) T.t R₁ T.numSlots T.K_0.card)
            ((R.Λ + R.convErrU K + outerU (farK K A_pass (by linarith) ρ₁ hρ) T.t R₁ T.numSlots
              T.K_0.card + K.C_ρ) / P.c_A) (P.C_r / P.c_A) P.C_r (K.c / 96) R₀ T.numSlots
            T.K_0.card := by
  have hc := trialCaps_of_outer hρ hL hLb hA hg hcs hF hE hS hout htwo hT' hmetric
  have hCA := C_A_pos P
  have hent := entryCoord_init (by linarith) hF.conv hS
  set c := farK K A_pass (by linarith) ρ₁ hρ with hcdef
  have hp : 0 ≤ (T.numSlots : ℝ) * (c.C_A * (c.cG * (T.K_0.card * Real.exp (-(c.ν * R₁))) ^ 2)) := by
    have := c.C_A_nn; have := c.cG_nn; positivity
  have ht : (0 : ℝ) ≤ 2 * T.t ^ Freedman.sPar := by
    have := Real.rpow_nonneg T.t_pos.le Freedman.sPar; linarith
  refine tile_row_bound_rec hL hc (hF.test.trans T.htest_sub_Q0) (μ := K.c / 96)
    (by have := K.hc; positivity) ?_ hR hR₁ hcs hent
    (fun k hk i hi => (hout.records k hk).U i hi) (lag_init hE) ?_ ?_
  · change K.c / 48 = 2 * (K.c / 96); ring
  · unfold outerU; linarith
  · unfold outerU; linarith

end

end Anderson3D.GapALegalForm
