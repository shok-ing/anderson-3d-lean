import Anderson3D.GapTransInputs
import Anderson3D.GapAPreStage
import Anderson3D.GapCCoreFix

/-!
# Transfer stored → exact, 18: the inputs of soundness below one threshold

**`exists_trialInputs`**: `GapA.Sched.TrialInputs` for the buffered entering families, below one `λ` and one clock
which are chosen before `σ`, the horizon, the stage, the tile and the state.
-/

namespace Anderson3D.GapTrans

open Set
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open Anderson3D.GapLoc Anderson3D.OrdinaryTile.GapAPre Anderson3D.GapA.Sched
open Anderson3D.GapALegal hiding SiteOK
open Anderson3D.GapALegalForm Anderson3D.GapAJoin Anderson3D.Multiscale Anderson3D.GapA
open Anderson3D.GapAUniform Anderson3D.Buf0 Anderson3D.GapCLegal Anderson3D.GapC.Geo
open Anderson3D.Multiscale.MasterRepair3 (FamPred)
open Anderson3D.FullAssemblyRepaired3
open AndersonTools

noncomputable section

/-- **The inputs of soundness** for the buffered families, with thresholds before `σ` and the horizon. -/
theorem exists_trialInputs (P₀ : ScaleParams) (B₀ : ℕ) (A_pass : ℝ) (hA : 1 ≤ A_pass) (hCsp₀ : 0 ≤ P₀.C_sp) :
    ∃ ℓ t₀ : ℝ, 0 < ℓ ∧ 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P),
      fld P = fld P₀ → P.C_met = P₀.C_met → P.C_sp = P₀.C_sp → P.M_aux = P₀.M_aux → P.Nc = P₀.Nc →
      (1 + (P.C_r + P.C_r / P.c_A)) / min P.c_A 1 ≤ A_pass →
      (2 * P.C_sp + 1) / min P.c_A 1 ≤ A_pass → H.lam ≤ ℓ → H.clock 0 ≤ t₀ →
      ∀ (Ic : Incl P) (π : Par) (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
        (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
        (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (I : SchedInp P H)
        (pSite : PrivCoord → Torus3D H.L) (F : SeedFam P_priv I pSite)
        (Qx : FamPred H PrivCoord PrivVal) (Rv η : ℝ),
        I.B = B₀ → CoordSmall P H η → SweepRoomSmall P H (P.C_r + 1) Rv →
        (∀ (s : Fin H.m) k aux, TileSmall (I.cfg s k aux) A_pass (P.C_A + 3) ∧ ConvSmall (I.cfg s k aux) Rv η ∧
          ConvSmall (I.cfg s k aux) Rv (2 * η)) →
        4 * η ≤ (1 - π.τ) / 2 * gapMin P → SweepSmall P H →
        InstallNumerics P H (stdScales H (swCord I.B 4096) (swSep P.q)) →
        H.clock 0 ≤ swClock I.B 4096 →
        ∀ (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (Kr c' : ℝ), 0 < c' → c' ≤ P.q * P.c_r →
          TrialInputs RL Kr c' (bufC Ic π (swCord I.B 4096) (swSep P.q) (ExtraQ π Qx)) := by
  obtain ⟨ℓ, t₁, hℓ, h1, hst⟩ := exists_stageStart P₀ B₀ A_pass hA hCsp₀ one_pos
  obtain ⟨ℓ₂, t₂, hℓ₂, h2, hfx⟩ := GapCCore.exists_trialFix_run P₀ B₀ hA hCsp₀
  refine ⟨min ℓ ℓ₂, min t₁ t₂, lt_min hℓ hℓ₂, lt_min h1 h2, ?_⟩
  intro P H hP hCm hCs hMa hNc hAg hAw hl ht Ic π PrivCoord _ _ PrivVal _ _ P_priv I pSite F Qx Rv η hIB hcs hrm hsm hη
    hsw hnum hsc RL Kr c' hc0 hc' ω s st_in prevCuts hB E hE hn
  have hs : H.clock s.val ≤ min t₁ t₂ := (sched_clock_anti H (Nat.zero_le s.val)).trans ht
  obtain ⟨hC, hCD, hA0, hCsp, c₀, hS, -⟩ := hst P H (congrArg Fld.c_r hP) (congrArg Fld.C_r hP)
    (congrArg Fld.c_A hP) (congrArg Fld.C_A hP) hCm hCs (congrArg Fld.d_col hP) hNc hAg hAw (hl.trans (min_le_left _ _)) Ic π PrivCoord PrivVal P_priv I pSite F Qx ω s st_in prevCuts Rv η hIB
    (hs.trans (min_le_left _ _)) hcs hrm (hsm s) hη hsw hnum hsc hB
  have h := hS E hE fun h => hn (Finset.mem_coe.2 (execCutsM_mono _ ω s st_in prevCuts (Finset.mem_coe.1 h)))
  obtain ⟨hX, hF⟩ := hfx P hP hCm hCs hMa hNc hAg hAw H I hIB (hl.trans (min_le_right _ _)) (ht.trans (min_le_right _ _))
  refine ⟨_, _, η, _, _, _, _, _, _, _, _, _, _, hF hC hA0 hc0 hc' hcs (fun s k aux => ⟨(hsm s k aux).1, (hsm s k aux).2.1⟩) s, fun j hj hSj => ?_⟩
  have hb := beforeIn_of_sound h hSj
  exact ⟨entryFacts_main h.stage hb (hX s) hj, entryFacts_retry h.stage hb (hX s) hj⟩

end

end Anderson3D.GapTrans
