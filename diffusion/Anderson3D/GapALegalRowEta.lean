import Anderson3D.GapALegalRowStored
import Anderson3D.MasterRepair3Constants

/-!
# Part A, O3: one coordinate margin `η` for the buffers, the conversions and the tiles

* `etaB a b`: the margin of the band, `min (1/16) (gap/16)`. It depends on the band only, so it can be
  chosen before `q`, `σ` and the horizon.
* `etaB_margin`: `4 η ≤ (1 - τ)/2 · gapMin P` for the profile and the parameters of the band.
* `exists_eta_band`: this `η` meets the buffer margin, `CoordSmall`, `SweepRoomSmall`, `TileSmall` and
  `ConvSmall` (at `η` and `2 η`) below one threshold for `λ` and for small clocks.
* `exists_rows_band3`: the row hypothesis of `GapAJoin.band_storedIn` from `Facts3` and `SweepFacts3`
  with the boxes `R₀ = C_r + 1`, `η = etaB a b`, and one more clock condition.
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.Multiscale Anderson3D.GapAJoin
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK
open Anderson3D.Buf0 Anderson3D.Stage0Discharge Anderson3D.GapCLegal Anderson3D.GapC.Geo
open Anderson3D.GapCGlue Anderson3D.GapLoc Anderson3D.FullAssemblyRepaired3
open Anderson3D.FullAssemblyRepaired (bandP)
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular)
open AndersonTools Filter Topology

noncomputable section

/-- **The coordinate margin of the band.** -/
def etaB (a b : ℝ) : ℝ := min (1 / 16) (bandGap (bandDelta (bandU a b) (bandV a b)) / 16)

lemma etaB_le (a b : ℝ) : etaB a b ≤ 1 / 16 := min_le_left _ _

variable {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)

include ha hab hb in
lemma etaB_pos : 0 < etaB a b := by
  have h := bandUV_spec ha hab hb
  exact lt_min (by norm_num) (div_pos (bandGap_pos (bandDelta_pos h.1 h.2.2.2.1)) (by norm_num))

section AfterQ

variable (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc)

/-- **`η` fits inside the buffers** at every disorder. -/
lemma etaB_margin {α : ℝ} (hα : 0 < α) (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b) :
    4 * etaB a b ≤ (1 - (profile3 q hq_lo hq_lt1 hα).τ) / 2 *
      gapMin (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt) := by
  rw [multiscale_gapMin]
  change 4 * etaB a b ≤ (1 - 1 / 2) / 2 * _
  have h : etaB a b ≤ _ := min_le_right _ _
  linarith

/-- **One `η` for all conditions.** `ℓ` and `Ex` are chosen before `σ` and the horizon. -/
theorem exists_eta_band {A : ℝ} (hA : 0 ≤ A) :
    ∃ η ℓ : ℝ, 0 < η ∧ η ≤ 1 / 16 ∧ 0 < ℓ ∧ ∃ Ex : ℝ → Prop, (∀ᶠ t in 𝓝[>] (0 : ℝ), Ex t) ∧
      ∀ (α : ℝ) (hα : 0 < α) (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b),
        let P := mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt
        ∀ H : HorizonConfig P,
        4 * η ≤ (1 - (profile3 q hq_lo hq_lt1 hα).τ) / 2 * gapMin P ∧
        (H.lam ≤ ℓ → (∀ s, Ex (H.clock s)) →
          CoordSmall P H η ∧ SweepRoomSmall P H (P.C_r + 1) (P.C_r + 2) ∧
          ∀ {s l : ℕ} (T : TileConfig P H s l), T.B_cap ≤ Freedman.BPar →
            TileSmall T A (P.C_A + 3) ∧ ConvSmall T (P.C_r + 2) η ∧
              ConvSmall T (P.C_r + 2) (2 * η)) := by
  have hCr := CrB_nn
  obtain ⟨ℓ, hℓ, Ex, hEx, h⟩ := exists_tile_small Freedman.BPar (C0 := 2 + 3) (R₀ := CrB + 1)
    (R := CrB + 2) hA (by norm_num) (by linarith) (by linarith) (etaB_pos ha hab hb) (etaB_le a b)
  exact ⟨etaB a b, ℓ, etaB_pos ha hab hb, etaB_le a b, hℓ, Ex, hEx, fun α hα σ hσ0 hσ_lt H =>
    ⟨etaB_margin ha hab hb q hq_lo hq_lt1 Nc hNc hα σ hσ0 hσ_lt, fun hl he =>
      h _ rfl rfl rfl H hl he⟩⟩

end AfterQ

/-- **The row exports of the stored run at the band parameters**: the row hypothesis of
`GapAJoin.band_storedIn`, from the numeric facts of `exists_constants3_run` with `R₀ = C_r + 1` and
`η = etaB a b`. The clock `t₀` is chosen before `σ` and the horizon. -/
theorem exists_rows_band3 (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc)
    {CH Cin : ℝ} (hCH : 0 ≤ CH) (hCin : 0 ≤ Cin) (hsp : 2 * stage0Csp ≤ Cin) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (σ_exec σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b)),
      let P := bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt
      let π := profile3 q hq_lo hq_lt1 exp3_pos
      ∀ (H : HorizonConfig P) (Ic : Incl P) (B0 : ℕ) (Cθ C₁ ℓ : ℝ) (Ex : ℝ → Prop) (C_pre R κ : ℝ),
        Facts3 H Ic π B0 Cθ C₁ ℓ Ex →
        SweepFacts3 H (parB3 ha hab hb hCin) hCH hCin C_pre (aPass3 Cin) (CrB + 1) R (etaB a b) κ →
        ∀ (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
          (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
          (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (I : SchedInp P H)
          (pSite : PrivCoord → Torus3D H.L) (F : SeedFam P_priv I pSite)
          (RL : RunLoc fun s : Fin H.m => sched F (aPass3 Cin) stageSign s) (K : ℝ)
          (Qx : FamPred H PrivCoord PrivVal) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
          (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ),
          I.B = Freedman.BPar → H.clock s ≤ t₀ →
          bufC Ic π (swCord Freedman.BPar 4096) (swSep q) (ExtraQ π Qx) s ω st_in prevCuts →
          let D := storedExec RL (stdRad H K ·.val)
          let sc := sched F (aPass3 Cin) stageSign s
          let dd := sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val)
          (∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
            SoundPrefixes sc ω (dd E) (st_in E)) →
          (∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
            ∀ j (hj : j < sc.order.length), (dd E sc.order[j]).accept = false →
              (OrdinaryTile.tileP (sc.retryCfg sc.order[j])).eventProb
                (trialFailM (sc.retryCfg sc.order[j])
                  (rollbackM sc (prefixAccM sc ω (dd E) (st_in E) j) sc.order[j])
                  (prefixAccM sc ω (dd E) (st_in E) j).mass
                  (sc.signOf (rollbackM sc (prefixAccM sc ω (dd E) (st_in E) j)
                    sc.order[j])) sc.A_pass) < 1) →
          ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
            ∃ (K : RowConst) (R : RunConst) (Rd : ℕ) (H_in C_in : ℝ),
              RunInputs sc ω (D.dec ω s st_in E) (st_in E) K R 4096 Rd H_in C_in ∧ RowTails K R Rd ∧
                K.C_ρ ≤ P.C_r + P.C_r / P.c_A := by
  have hsp0 : (0 : ℝ) ≤ 2 * stage0Csp := by unfold stage0Csp stage0Cdec; norm_num
  obtain ⟨g1, g2⟩ := aPass3_row hCin
  obtain ⟨t₀, h0, -, h⟩ := exists_rows_stored (bandRef ha hab hb q hq_lo hq_lt1 Nc hNc) Freedman.BPar
    (aPass3 Cin) (aPass3_ge_one hCin) hsp0
  refine ⟨t₀, h0, ?_⟩
  intro σ_exec σ hσ0 hσ_lt P π H Ic B0 Cθ C₁ ℓ Ex C_pre R κ hF hSF PrivCoord _ _ PrivVal _ _ P_priv I
    pSite F RL K Qx ω s st_in prevCuts hIB hs hin D sc dd hsound hretry
  have hw : (2 * P.C_sp + 1) / min P.c_A 1 ≤ aPass3 Cin := by
    refine le_trans ?_ g2
    change (2 * (2 * stage0Csp) + 1) / min (1 / 2 : ℝ) 1 ≤ _
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  refine h P H rfl rfl rfl rfl rfl rfl g1 hw hSF.lam_one hSF.lam_half Ic π PrivCoord PrivVal P_priv I
    pSite F RL K Qx ω s st_in prevCuts R (etaB a b) hIB hs hSF.coord hSF.room
    (fun k aux => hSF.tileSmall (I.cfg s k aux) hIB.le)
    (etaB_margin ha hab hb q hq_lo hq_lt1 Nc hNc exp3_pos σ hσ0
      (hσ_lt.trans_le (min_le_right _ _))) hF.small.sweep ?_ ?_ ?_ hsound hretry
  · rw [hIB]; exact hF.install
  · rw [hIB]; exact hF.sweepClock
  · rw [hIB]; exact hin

end

end Anderson3D.GapALegal
