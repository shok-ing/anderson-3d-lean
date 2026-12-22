import Anderson3D.BdryRate
import Anderson3D.GapALegalRowJoinRow

/-!
# Boundary values, step (11), part 8: the sweep increment along the stored run, uniform constant

`JoinRow` hides the row constants `K`, `R` behind an existential, so `sweep_green_rate` gives no uniform
constant from it. Here the row data of the finished proof (`runInputs_sched`, `rowTails_of_rowSmall`) are
used with their explicit constants.

* `sweepC P` : the constant; it depends on `c_A, C_A, C_r, C_sp` only.
* `SweepGreenRow z T` : at every energy off the new cuts the sweep of the stored run moves each entry of
  the full inverse, at two survivors without a planned flip in this stage, by at most `sweepC · t_s^s`.
* `exists_sweepGreenRow` : this holds for all horizons whose first clock is below one threshold which
  depends on the band, `q` and `Cin` only. Same hypotheses as `exists_joinRow`, without the energy records.
-/

namespace Anderson3D.Bdry

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.Multiscale
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK
open Anderson3D.GapAJoin Anderson3D.Buf0 Anderson3D.Stage0Discharge Anderson3D.GapCLegal
open Anderson3D.GapC.Geo Anderson3D.GapCGlue Anderson3D.GapLoc Anderson3D.FullAssemblyRepaired3
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular)
open AndersonTools

noncomputable section

/-- The constant of the sweep increment. -/
def sweepC (P : ScaleParams) : ℝ :=
  4096 * ((2 + (P.C_r + P.C_r / P.c_A) * (P.C_r + 1)) / min P.c_A 1 + 3 * (P.C_r + 1) *
    max ((1 + (P.C_r + P.C_r / P.c_A)) / min P.c_A 1) ((2 * P.C_sp + 1) / min P.c_A 1)) + 2 / P.C_A

lemma sweepC_nonneg (P : ScaleParams) : 0 ≤ sweepC P := by
  have h1 := P.hcA_pos
  have h2 : 0 < P.C_r := P.hcr_pos.trans_le P.hcr_le
  have h3 : 0 < P.C_A := P.hcA_pos.trans_le P.hcA_le
  have h4 : 0 < min P.c_A 1 := lt_min h1 one_pos
  have h5 : 0 ≤ max ((1 + (P.C_r + P.C_r / P.c_A)) / min P.c_A 1) ((2 * P.C_sp + 1) / min P.c_A 1) :=
    le_max_of_le_left (by positivity)
  unfold sweepC; positivity

lemma act_sweepEndM {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {s : ℕ}
    (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k) (st0 : GlobalStageState H.L)
    {i : Torus3D H.L} (hi : i ∈ (sweepEndM sch ω d st0).activeSet) :
    i ∈ (sweepRunM sch ω d st0).st.activeSet := by
  have h := (Finset.mem_filter.1 hi).2
  rw [sweepEndM_site_kind] at h
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩

set_option maxHeartbeats 1600000 in
/-- The increment along the stored run, below one clock chosen before the horizon. -/
theorem exists_sweepGreen_stored (P₀ : ScaleParams) (B₀ : ℕ) (A_pass : ℝ) (hA : 1 ≤ A_pass)
    (hCsp₀ : 0 ≤ P₀.C_sp) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P),
      P.c_r = P₀.c_r → P.C_r = P₀.C_r → P.c_A = P₀.c_A → P.C_A = P₀.C_A → P.C_met = P₀.C_met →
      P.C_sp = P₀.C_sp → (1 + (P.C_r + P.C_r / P.c_A)) / min P.c_A 1 ≤ A_pass →
      (2 * P.C_sp + 1) / min P.c_A 1 ≤ A_pass → H.lam ≤ 1 → 4 * H.lam * (P.C_r + 1) ≤ 1 →
      ∀ (Ic : Incl P) (π : Par) (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
        (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
        (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (I : SchedInp P H)
        (pSite : PrivCoord → Torus3D H.L) (F : SeedFam P_priv I pSite)
        (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (K : ℝ)
        (Qx : FamPred H PrivCoord PrivVal) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
        (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ) (Rv η : ℝ),
        I.B = B₀ → H.clock 0 ≤ t₀ → CoordSmall P H η → SweepRoomSmall P H (P.C_r + 1) Rv →
        (∀ k aux, TileSmall (I.cfg s k aux) A_pass (P.C_A + 3) ∧ ConvSmall (I.cfg s k aux) Rv η ∧
          ConvSmall (I.cfg s k aux) Rv (2 * η)) →
        4 * η ≤ (1 - π.τ) / 2 * gapMin P → SweepSmall P H →
        InstallNumerics P H (stdScales H (swCord I.B 4096) (swSep P.q)) →
        bufC Ic π (swCord I.B 4096) (swSep P.q) (ExtraQ π Qx) s ω st_in prevCuts →
        let D := storedExec RL (stdRad H K ·.val)
        let sc := sched F A_pass stageSign s
        let dd := sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val)
        ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
          SoundPrefixes sc ω (dd E) (st_in E) →
          (∀ j (hj : j < sc.order.length), (dd E sc.order[j]).accept = false →
            (OrdinaryTile.tileP (sc.retryCfg sc.order[j])).eventProb
              (trialFailM (sc.retryCfg sc.order[j])
                (rollbackM sc (prefixAccM sc ω (dd E) (st_in E) j) sc.order[j])
                (prefixAccM sc ω (dd E) (st_in E) j).mass
                (sc.signOf (rollbackM sc (prefixAccM sc ω (dd E) (st_in E) j)
                  sc.order[j])) sc.A_pass) < 1) →
          ∀ i ∈ (execSweepStateM D ω s st_in E).activeSet,
          ∀ j ∈ (execSweepStateM D ω s st_in E).activeSet,
            planSign ω s i = planSign ω (s + 1) i → planSign ω s j = planSign ω (s + 1) j →
            ‖(execSweepStateM D ω s st_in E).fullRes i j - (st_in E).fullRes i j‖ ≤
              sweepC P * H.clock s ^ Freedman.sPar := by
  have hA0 : 0 ≤ A_pass := zero_le_one.trans hA
  have hC₀ : 0 ≤ schedC B₀ := zero_le_one.trans (one_le_schedC B₀)
  obtain ⟨t₁, h0, -, h⟩ := exists_rowSmall P₀ (schedC B₀) A_pass hC₀ hA0 hCsp₀
  have hCr0 : 0 < P₀.C_r := P₀.hcr_pos.trans_le P₀.hcr_le
  refine ⟨min (min t₁ (1 / (P₀.C_r + 1) ^ 2)) (min (schedTstar B₀) (swClock B₀ 4096)),
    lt_min (lt_min h0 (by positivity)) (lt_min (schedTstar_pos B₀) (swClock_pos B₀ 4096)), ?_⟩
  intro P H e1 e2 e3 e4 e5 e6 hAg hAw hlam hhalf Ic π PrivCoord _ _ PrivVal _ _ P_priv I pSite F RL K Qx
    ω s st_in prevCuts Rv η hIB hc0 hcs hrm hsm hη hsw hnum hin D sc dd E hE hn hS' hretry i hi j hj hsi hsj
  subst hIB
  have hs : H.clock s ≤ _ := (GapC.clock_le_zero H s).trans hc0
  have ht : H.clock s ≤ schedTstar I.B := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsc : H.clock 0 ≤ swClock I.B 4096 := hc0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCsp : 0 ≤ P.C_sp := by rw [e6]; exact hCsp₀
  have hCr : 0 < P.C_r := P.hcr_pos.trans_le P.hcr_le
  have hCA : 0 < P.C_A := P.hcA_pos.trans_le P.hcA_le
  have hn' := mem_execCuts_of_prev hn
  have hO := schedOK_stored (RL := RL) (K := K) ω s
  have hB := (hin.1.1 E hE hn').1
  have hb := hB.buf
  have hT := sweepTruth_of_entry (sched F A_pass stageSign s) ω hsw hb hO.rule hO.seed
    (hin.1.2.sign_cons E hE hn') (hin.2.aux E hE hn')
  have hS : SoundPrefixes sc ω (D.dec ω s st_in E) (st_in E) := hS'
  have hCm := committed_of_sound hO hS hretry
  have hSm := h P H s.val hCsp e1 e2 e3 e4 e5 e6 (hs.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hV := sched_valid F A_pass stageSign s
  have hR := runInputs_sched F A_pass stageSign s ω (D.dec ω s st_in E) (st_in E) hSm ht hA hAg hAw hlam
    hhalf (rowCD_ge H s.val hlam) hcs hrm hsm hb.legal hb.stage_eq
    (stageSites_of_buffered hb (coordMargin_Bf Ic π s hη) (hin.1.2.clock_eq E hE hn') hT.entry_aux) hT
    hCm hS (metricSweep_sound F A_pass stageSign s ω (D.dec ω s st_in E) (st_in E) hS hnum ht hsc hB.met)
  have hsq : Real.sqrt (H.clock s) * (P.C_r + 1) ≤ 1 := by
    have h1 : H.clock s ≤ 1 / (P.C_r + 1) ^ 2 := by
      rw [e2]; exact hs.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : Real.sqrt (H.clock s) ≤ 1 / (P.C_r + 1) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by rw [div_pow, one_pow]; exact h1⟩
    calc _ ≤ 1 / (P.C_r + 1) * (P.C_r + 1) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 1 := by field_simp
  have hmain := sweep_green_rate hR (rowTails_of_rowSmall hSm) hCA (sweepRunM_mass_q _ _ _ _ _ _ _ hV hT hCm) hV hT hCm
    (fun x hx hk => by
      have h1 := hb.legal.coupled_cons x hx hk
      rwa [hb.legal.t_eq, hb.stage_eq] at h1) hsq (act_sweepEndM _ _ _ _ hi)
    (act_sweepEndM _ _ _ _ hj) hsi hsj
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (H.clock_pos _).le _))
  have hm : 0 < min P.c_A 1 := lt_min P.hcA_pos one_pos
  have hg := hSm.green
  have hp := hSm.pass
  unfold rateC sweepC
  have h3 := max_le_max hg hp
  have h4 : 0 ≤ 3 * (P.C_r + 1) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  have h6 := mul_le_mul_of_nonneg_left (add_le_add_right h5
    ((2 + (P.C_r + P.C_r / P.c_A) * (P.C_r + 1)) / min P.c_A 1)) (by norm_num : (0 : ℝ) ≤ 4096)
  exact add_le_add_left h6 (2 / P.C_A)

section Skel

open Set

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- **Row: Green increments of the sweep** of the stored run. -/
def SweepGreenRow {k : Consts3 ha hab hb} (z : Hz k) (T : StoredData z.I) : Prop :=
  ∀ ω (s : Fin z.H.m) st_in prevCuts, Buf3 z T s ω st_in prevCuts → ∀ E ∈ Ioo z.P.u z.P.v,
    E ∉ (execCutsM (Ex3 z T) ω s st_in prevCuts : Set ℝ) →
    ∀ i ∈ (execSweepStateM (Ex3 z T) ω s st_in E).activeSet,
    ∀ j ∈ (execSweepStateM (Ex3 z T) ω s st_in E).activeSet,
      planSign ω s i = planSign ω (s + 1) i → planSign ω s j = planSign ω (s + 1) j →
      ‖(execSweepStateM (Ex3 z T) ω s st_in E).fullRes i j - (st_in E).fullRes i j‖ ≤
        sweepC z.P * z.H.clock s ^ Freedman.sPar

/-- **`SweepGreenRow` in full**, from soundness and retry. `t₀` depends on the band, `q`, `Cin` only. -/
theorem exists_sweepGreenRow (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) {Cin : ℝ} (hCin : 0 ≤ Cin)
    (hsp : 2 * stage0Csp ≤ Cin) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ k : Consts3 ha hab hb, k.q = q → k.Cin = Cin →
      k.R₀ = CrB + 1 → k.η = etaB a b →
      ∀ (z : Hz k) (T : StoredData z.I), z.H.clock 0 ≤ t₀ → SoundRow z T → RetryRow z T → SweepGreenRow z T := by
  have hsp0 : (0 : ℝ) ≤ 2 * stage0Csp := by unfold stage0Csp stage0Cdec; norm_num
  obtain ⟨g1, g2⟩ := aPass3_row hCin
  obtain ⟨t₀, h1, h⟩ := exists_sweepGreen_stored
    (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) Freedman.BPar (aPass3 Cin) (aPass3_ge_one hCin)
    hsp0
  refine ⟨t₀, h1, ?_⟩
  intro k eq ei hR hη z T ht hsound hretry
  subst eq ei
  have hSF := (k.num z.σ z.hσ0 z.hσ_lt z.H).2.2.1
  rw [hR, hη] at hSF
  have hF := z.facts
  have hw : (2 * z.P.C_sp + 1) / min z.P.c_A 1 ≤ aPass3 k.Cin := by
    refine le_trans ?_ g2
    change (2 * (2 * stage0Csp) + 1) / min (1 / 2 : ℝ) 1 ≤ _
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  intro ω s st_in prevCuts hB E hE hn
  exact h z.P z.H rfl rfl rfl rfl rfl rfl g1 hw hSF.lam_one hSF.lam_half z.Ic
    k.π _ _ _ z.I _ (privFam z.I) (RL3 z T) k.Kr _ ω s st_in prevCuts k.R (etaB a b) rfl
    ht hSF.coord hSF.room (fun j aux => hSF.tileSmall (z.I.cfg s j aux) le_rfl)
    (etaB_margin ha hab hb k.q k.hq_lo k.hq_lt1 4096 (by norm_num) exp3_pos z.σ z.hσ0
      (z.hσ_lt.trans_le (min_le_right _ _))) hF.small.sweep hF.install hB E hE hn
    (hsound ω s st_in prevCuts hB E hE hn) (hretry ω s st_in prevCuts hB E hE hn)

end Skel

end

end Anderson3D.Bdry
