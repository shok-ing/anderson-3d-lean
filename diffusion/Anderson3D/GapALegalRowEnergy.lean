import Anderson3D.GapAJoinEnergySched
import Anderson3D.GapAPreTarget

/-!
# Part A, O3: the energy row of the target

* `exists_energy_stored`: the energy records of the finished sweep along the stored run, for the buffered
  entering families, from soundness and the retry bound (`GapAJoin.exists_energy_sched`).
* `exists_energyRow`: `EnergyRow` in the objects of the skeleton, from `SoundRow` and `RetryRow`.
* `energyThm`: `EnergyThm`, the energy input of `anderson3d_pure_AC_of_stage`.
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.Multiscale Anderson3D.GapAJoin
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK
open Anderson3D.Buf0 Anderson3D.Stage0Discharge Anderson3D.GapCLegal Anderson3D.GapC.Geo
open Anderson3D.GapCGlue Anderson3D.GapLoc Anderson3D.FullAssemblyRepaired3 Anderson3D.GapALegalForm
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular)
open AndersonTools Filter Topology

noncomputable section

/-- **Energy records along the stored run**, below one clock chosen before the horizon. -/
theorem exists_energy_stored (P₀ : ScaleParams) (B₀ : ℕ) (A_pass : ℝ) (hA : 1 ≤ A_pass)
    (hCsp₀ : 0 ≤ P₀.C_sp) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P),
      P.c_r = P₀.c_r → P.C_r = P₀.C_r → P.c_A = P₀.c_A → P.C_A = P₀.C_A → P.C_met = P₀.C_met →
      P.C_sp = P₀.C_sp → P.w = P₀.w → P.d_col = P₀.d_col → P.Nc = P₀.Nc →
      (1 + (P.C_r + P.C_r / P.c_A)) / min P.c_A 1 ≤ A_pass →
      (2 * P.C_sp + 1) / min P.c_A 1 ≤ A_pass → H.lam ≤ 1 → 4 * H.lam * (P.C_r + 1) ≤ 1 →
      ∀ (Ic : Incl P) (π : Par) (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
        (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
        (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (I : SchedInp P H)
        (pSite : PrivCoord → Torus3D H.L) (F : SeedFam P_priv I pSite)
        (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (K : ℝ)
        (Qf : FamPred H PrivCoord PrivVal) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
        (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ) (Rv η : ℝ),
        I.B = B₀ → H.clock 0 ≤ t₀ → CoordSmall P H η → SweepRoomSmall P H (P.C_r + 1) Rv →
        (∀ k aux, TileSmall (I.cfg s k aux) A_pass (P.C_A + 3) ∧ ConvSmall (I.cfg s k aux) Rv η ∧
          ConvSmall (I.cfg s k aux) Rv (2 * η)) →
        4 * η ≤ (1 - π.τ) / 2 * gapMin P → SweepSmall P H →
        InstallNumerics P H (stdScales H (swCord I.B 4096) (swSep P.q)) →
        bufC Ic π (swCord I.B 4096) (swSep P.q) (ExtraQ π Qf) s ω st_in prevCuts →
        let D := storedExec RL (stdRad H K ·.val)
        let sc := sched F A_pass stageSign s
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
          ∀ Chi Chi₀ C_e : ℝ, 0 ≤ Chi → Chi ≤ Chi₀ → enC P.w ((P.c_r / P.C_A) ^ 2) Chi₀ ≤ C_e →
            EnergyRecords P (st_in E) (sweepN sc (dd E)) (sweepSeq sc ω (dd E) (st_in E)) Chi
              ((P.c_r / P.C_A) ^ 2) (C_e * formClk (H.clock s)) := by
  obtain ⟨t₁, a0, hf⟩ := exists_energy_sched P₀ B₀ A_pass hA hCsp₀
  refine ⟨min t₁ (min (schedTstar B₀) (swClock B₀ 4096)),
    lt_min a0 (lt_min (schedTstar_pos B₀) (swClock_pos B₀ 4096)), ?_⟩
  intro P H e1 e2 e3 e4 e5 e6 e7 e8 e9 hAg hAw hlam hhalf Ic π PrivCoord _ _ PrivVal _ _ P_priv I pSite F
    RL K Qf ω s st_in prevCuts Rv η hIB h0 hcs hrm hsm hη hsw hnum hin D sc dd hsound hretry E hE hn
  have hs : H.clock s ≤ _ := (GapC.clock_le_zero H s).trans h0
  have ht : H.clock s ≤ schedTstar I.B := by
    rw [hIB]; exact hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsc : H.clock 0 ≤ swClock I.B 4096 := by
    rw [hIB]; exact h0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hn' := mem_execCuts_of_prev hn
  have hO := schedOK_stored (RL := RL) (K := K) ω s
  have hB := (hin.1.1 E hE hn').1
  have hS : SoundPrefixes sc ω (D.dec ω s st_in E) (st_in E) := hsound E hE hn
  exact hf P H e1 e2 e3 e4 e5 e6 e7 e8 e9 hAg hAw hlam hhalf PrivCoord PrivVal P_priv I pSite F stageSign s
    ω (D.dec ω s st_in E) (st_in E) (Bf P H Ic π) Rv η I.B 4096 _ _ _ _ hIB
    (hs.trans (min_le_left _ _)) hcs hrm hsm hB.buf (coordMargin_Bf Ic π s hη)
    (hin.1.2.clock_eq E hE hn')
    (sweepTruth_of_entry sc ω hsw hB.buf hO.rule hO.seed (hin.1.2.sign_cons E hE hn')
      (hin.2.aux E hE hn'))
    (committed_of_sound hO hS (hretry E hE hn)) hS
    (metricSweep_sound F A_pass stageSign s ω (D.dec ω s st_in E) (st_in E) hS hnum ht hsc hB.met)

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- **`EnergyRow` of the skeleton** from soundness and the retry bound. `C₀` and `t₀` depend on the band,
`q` and `Cin` only. -/
theorem exists_energyRow (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) {Cin : ℝ} (hCin : 0 ≤ Cin)
    (hsp : 2 * stage0Csp ≤ Cin) :
    ∃ C₀ t₀ : ℝ, 0 < C₀ ∧ 0 < t₀ ∧ ∀ k : Consts3 ha hab hb, k.q = q → k.Cin = Cin →
      k.R₀ = CrB + 1 → k.η = etaB a b →
      ∀ (z : Hz k) (T : StoredData z.I), z.H.clock 0 ≤ t₀ → SoundRow z T → RetryRow z T →
        ∀ Ce, C₀ ≤ Ce → EnergyRow z T Ce := by
  have hsp0 : (0 : ℝ) ≤ 2 * stage0Csp := by unfold stage0Csp stage0Cdec; norm_num
  obtain ⟨g1, g2⟩ := aPass3_row hCin
  set P₀ := bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num) with hP₀
  obtain ⟨t₀, h1, h⟩ := exists_energy_stored P₀ Freedman.BPar (aPass3 Cin) (aPass3_ge_one hCin) hsp0
  have hcr := P₀.hcr_pos
  have hCA : 0 < P₀.C_A := P₀.hcA_pos.trans_le P₀.hcA_le
  refine ⟨enC P₀.w ((P₀.c_r / P₀.C_A) ^ 2) P₀.C_broad, t₀,
    enC_pos P₀.hw_pos (by positivity) (P₀.hcbroad_pos.trans_le P₀.hcbroad_le).le, h1, ?_⟩
  intro k eq ei hR hη z T ht hS hRt Ce hCe ω s st_in prevCuts hin E hE hn
  subst eq ei
  have hSF := (k.num z.σ z.hσ0 z.hσ_lt z.H).2.2.1
  rw [hR, hη] at hSF
  have hF := z.facts
  have hw : (2 * z.P.C_sp + 1) / min z.P.c_A 1 ≤ aPass3 k.Cin := by
    refine le_trans ?_ g2
    change (2 * (2 * stage0Csp) + 1) / min (1 / 2 : ℝ) 1 ≤ _
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  exact h z.P z.H rfl rfl rfl rfl rfl rfl rfl rfl rfl g1 hw hSF.lam_one hSF.lam_half z.Ic
    k.π _ _ _ z.I _ (privFam z.I) (RL3 z T) k.Kr _ ω s st_in prevCuts k.R (etaB a b) rfl
    ht hSF.coord hSF.room (fun j aux => hSF.tileSmall (z.I.cfg s j aux) le_rfl)
    (etaB_margin ha hab hb k.q k.hq_lo k.hq_lt1 4096 (by norm_num) exp3_pos z.σ z.hσ0
      (z.hσ_lt.trans_le (min_le_right _ _))) hF.small.sweep hF.install hin
    (hS ω s st_in prevCuts hin) (hRt ω s st_in prevCuts hin) E hE hn _ _ Ce
    (z.P.hcbroad_pos.trans_le z.P.hcbroad_le).le le_rfl hCe

/-- **`EnergyThm`**, the energy input of `anderson3d_pure_AC_of_stage`. -/
theorem energyThm (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (CH : ℝ) {Cin : ℝ} (C_pre : ℝ)
    (hsp : 2 * stage0Csp ≤ Cin) :
    EnergyThm ha hab hb CH Cin C_pre := by
  have hsp0 : (0 : ℝ) ≤ 2 * stage0Csp := by unfold stage0Csp stage0Cdec; norm_num
  have hCin : 0 ≤ Cin := hsp0.trans hsp
  intro q hq_lo hq_lt1
  obtain ⟨C₀, t₀, c0, h0, h⟩ := exists_energyRow (ha := ha) (hab := hab) (hb := hb) q hq_lo hq_lt1 hCin hsp
  refine ⟨C₀, c0, fun _ _ _ => 0, fun _ _ _ _ => 1, fun _ _ _ _ t => t ≤ t₀, fun _ _ _ _ => one_pos,
    fun _ _ _ _ => Filter.mem_of_superset (Ioc_mem_nhdsGT h0) fun _ h => h.2, ?_⟩
  intro c _ e2 _ e4 e5 e6 _ e8 _ hz z hS hR
  exact h c.k e4 e2 e6 e8 z _ ((hz z).2 0) hS hR _ (by rw [e5])

end

end Anderson3D.GapALegal
