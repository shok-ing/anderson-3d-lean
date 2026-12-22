import Anderson3D.GapAPreStage
import Anderson3D.GapCGlueTwoPass
import Anderson3D.GapALegalRowJoinRow

/-!
# Part A, O3: the first trial along the buffered families, from the form records

* `exists_firstStep_stored`: `GapCGlue.FirstStep` for the entering families `bufC`, from the form records
  of the trial at position `j`, which may use soundness before `j`.
* `RecordRow`: these records for the stored run of the skeleton.
* `exists_firstStep`: `FirstStep` in the objects of the skeleton, below one threshold for `λ` and one
  clock which depend on the band, `q`, `Cin` and the constant of the records only.
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.Multiscale Anderson3D.GapAJoin
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK
open Anderson3D.Buf0 Anderson3D.Stage0Discharge Anderson3D.GapCLegal Anderson3D.GapC.Geo
open Anderson3D.GapCGlue Anderson3D.GapLoc Anderson3D.FullAssemblyRepaired3 Anderson3D.GapALegalForm
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular)
open AndersonTools Set

noncomputable section

/-- **`FirstStep` along the buffered families**, below one `λ` and one clock chosen before the horizon.
The records at position `j` may use soundness before `j`. -/
theorem exists_firstStep_stored (P₀ : ScaleParams) (B₀ : ℕ) (A_pass : ℝ) (hA : 1 ≤ A_pass)
    (hCsp₀ : 0 ≤ P₀.C_sp) {C_L : ℝ} (hC_L : 0 < C_L) :
    ∃ ℓ t₀ : ℝ, 0 < ℓ ∧ 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P),
      P.c_r = P₀.c_r → P.C_r = P₀.C_r → P.c_A = P₀.c_A → P.C_A = P₀.C_A → P.C_met = P₀.C_met →
      P.C_sp = P₀.C_sp → P.d_col = P₀.d_col → P.Nc = P₀.Nc →
      (1 + (P.C_r + P.C_r / P.c_A)) / min P.c_A 1 ≤ A_pass →
      (2 * P.C_sp + 1) / min P.c_A 1 ≤ A_pass → H.lam ≤ ℓ → H.clock 0 ≤ t₀ →
      ∀ (Ic : Incl P) (π : Par) (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
        (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
        (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (I : SchedInp P H)
        (pSite : PrivCoord → Torus3D H.L) (F : SeedFam P_priv I pSite)
        (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (rad : Fin H.m → ℝ)
        (Qx : FamPred H PrivCoord PrivVal) (Rv η C_pre : ℝ),
        I.B = B₀ → CoordSmall P H η → SweepRoomSmall P H (P.C_r + 1) Rv →
        (∀ (s : Fin H.m) k aux, TileSmall (I.cfg s k aux) A_pass (P.C_A + 3) ∧
          ConvSmall (I.cfg s k aux) Rv η ∧ ConvSmall (I.cfg s k aux) Rv (2 * η)) →
        4 * η ≤ (1 - π.τ) / 2 * gapMin P → SweepSmall P H →
        InstallNumerics P H (stdScales H (swCord I.B 4096) (swSep P.q)) → CpreIn P C_pre →
        (∀ ω (s : Fin H.m) st_in prevCuts,
          bufC Ic π (swCord I.B 4096) (swSep P.q) (ExtraQ π Qx) s ω st_in prevCuts →
          ∀ E ∈ Ioo P.u P.v, E ∉ (execCutsM (storedExec RL rad) ω s st_in prevCuts : Set ℝ) →
          let sc := sched F A_pass stageSign s
          let d := sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E
          ∀ j (hj : j < sc.order.length), GapTrans.SoundBefore sc ω d (st_in E) j →
            TrialRecords F A_pass stageSign s ω d (st_in E) j (sc.cfg sc.order[j])
              (stageSign (prefixAccM sc ω d (st_in E) j).st) (prefixAccM sc ω d (st_in E) j).st
              (C_L * formClk (H.clock s))) →
        FirstStep RL rad (bufC Ic π (swCord I.B 4096) (swSep P.q) (ExtraQ π Qx)) C_pre := by
  obtain ⟨ℓ, t₁, h0, h1, h⟩ := exists_stageStart P₀ B₀ A_pass hA hCsp₀ hC_L
  refine ⟨ℓ, min t₁ (swClock B₀ 4096), h0, lt_min h1 (swClock_pos B₀ 4096), ?_⟩
  intro P H e1 e2 e3 e4 e5 e6 e7 e8 hAg hAw hl hs Ic π PrivCoord _ _ PrivVal _ _ P_priv I pSite F RL rad Qx Rv η
    C_pre hIB hcs hrm hsm hη hsw hnum hCp hrec ω s st_in prevCuts hin E hE hn sc d j hj hb
  obtain ⟨hC, hCD, hA0, hCsp, c, hst, -, -, hsmall⟩ := h P H e1 e2 e3 e4 e5 e6 e7 e8 hAg hAw hl Ic π
    PrivCoord PrivVal P_priv I pSite F Qx ω s st_in prevCuts Rv η hIB
    (((GapC.clock_le_zero H s).trans hs).trans (min_le_left _ _)) hcs hrm (hsm s) hη hsw hnum
    (by rw [hIB]; exact hs.trans (min_le_right _ _)) hin
  have hS := hst E hE (mem_execCuts_of_prev hn)
  exact trialIn_main hS.stage (GapAPre.beforeIn_of_sound hS hb) hj hS.fit hCp (hsmall _ _)
    (hrec ω s st_in prevCuts hin E hE hn j hj hb)

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- **Row: form records of the first trial** of every tile of the stored run, given soundness before it.
`C_L` is the constant of the records. -/
abbrev RecordRow {k : Consts3 ha hab hb} (z : Hz k) (T : StoredData z.I) (C_L : ℝ) : Prop :=
  ∀ ω (s : Fin z.H.m) st_in prevCuts, Buf3 z T s ω st_in prevCuts → ∀ E ∈ Ioo z.P.u z.P.v,
    E ∉ (execCutsM (Ex3 z T) ω s st_in prevCuts : Set ℝ) →
    let sc := sched (privFam z.I) (aPass3 k.Cin) stageSign s
    let d := sweepDec ((RL3 z T).sweep s) z.P.u z.P.v ω (runPair (RL3 z T) z.P.u z.P.v ω s.val) E
    ∀ j (hj : j < sc.order.length), GapTrans.SoundBefore sc ω d (st_in E) j →
      TrialRecords (privFam z.I) (aPass3 k.Cin) stageSign s ω d (st_in E) j (sc.cfg sc.order[j])
        (stageSign (prefixAccM sc ω d (st_in E) j).st) (prefixAccM sc ω d (st_in E) j).st
        (C_L * formClk (z.H.clock s))

/-- **`FirstStep` in the objects of the skeleton.** -/
theorem exists_firstStep (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) {Cin C_L : ℝ} (hCin : 0 ≤ Cin)
    (hsp : 2 * stage0Csp ≤ Cin) (hC_L : 0 < C_L) :
    ∃ ℓ₀ t₀ : ℝ, 0 < ℓ₀ ∧ 0 < t₀ ∧ ∀ k : Consts3 ha hab hb, k.q = q → k.Cin = Cin →
      k.R₀ = CrB + 1 → k.η = etaB a b → k.ℓ ≤ ℓ₀ → (∀ t, k.Ex t → t ≤ t₀) →
      ∀ (z : Hz k) (T : StoredData z.I) (C_pre : ℝ), CpreIn z.P C_pre → RecordRow z T C_L →
        FirstStep (RL3 z T) (stdRad z.H k.Kr ·.val) (Buf3 z T) C_pre := by
  have hsp0 : (0 : ℝ) ≤ 2 * stage0Csp := by unfold stage0Csp stage0Cdec; norm_num
  obtain ⟨g1, g2⟩ := aPass3_row hCin
  obtain ⟨ℓ₀, t₀, h0, h1, h⟩ := exists_firstStep_stored
    (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) Freedman.BPar (aPass3 Cin) (aPass3_ge_one hCin)
    hsp0 hC_L
  refine ⟨ℓ₀, t₀, h0, h1, ?_⟩
  intro k eq ei hR hη hℓ hEx z T C_pre hCp hrec
  subst eq ei
  have hSF := (k.num z.σ z.hσ0 z.hσ_lt z.H).2.2.1
  rw [hR, hη] at hSF
  have hF := z.facts
  have hw : (2 * z.P.C_sp + 1) / min z.P.c_A 1 ≤ aPass3 k.Cin := by
    refine le_trans ?_ g2
    change (2 * (2 * stage0Csp) + 1) / min (1 / 2 : ℝ) 1 ≤ _
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  exact h z.P z.H rfl rfl rfl rfl rfl rfl rfl rfl g1 hw (hF.lam_le.trans hℓ) (hEx _ (hF.extra 0).1) z.Ic
    k.π _ _ _ z.I _ (privFam z.I) (RL3 z T) (stdRad z.H k.Kr ·.val) _ k.R (etaB a b) C_pre rfl hSF.coord
    hSF.room (fun s j aux => hSF.tileSmall (z.I.cfg s j aux) le_rfl)
    (etaB_margin ha hab hb k.q k.hq_lo k.hq_lt1 4096 (by norm_num) exp3_pos z.σ z.hσ0
      (z.hσ_lt.trans_le (min_le_right _ _))) hF.small.sweep hF.install hCp hrec

end

end Anderson3D.GapALegal
