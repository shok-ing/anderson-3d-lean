import Anderson3D.GapAPreExact
import Anderson3D.GapALegalRowStored
import Anderson3D.GapARetrySched
import Anderson3D.GapBIn30

/-!
# Part A, prefix legality: the data at the start of a stage

* `metricSweep_start`: the metric data of a sweep before any decision.
* **`exists_stageStart`**: `StageStart` and `FormSmall` of every tile from the entering family predicate
  `bufC`, below one `λ` and one clock which are chosen before `σ`, the horizon, the stage and the state.
  All smallness conditions of the first trial and of the retry hold together for the row constants
  `rowParOf P (schedC B₀) (rowCD P) A_pass`.
* `exists_cPre_const`: one `C_pre` with `CpreIn` for all parameters with the same constants.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal hiding SiteOK
open Anderson3D.GapALegalForm Anderson3D.GapAJoin Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.Multiscale AndersonTools Anderson3D.GapAL Anderson3D.GapLoc
open Anderson3D.GapCGlue Anderson3D.GapA Anderson3D.Buf0 Anderson3D.GapCLegal Anderson3D.GapC.Geo
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular)
open Anderson3D.FullAssemblyRepaired3

noncomputable section

section Start

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P : ScaleParams} {H : HorizonConfig P}
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}

/-- **Metric data before any decision**: no trial is committed, so the alarm clause is empty. -/
theorem metricSweep_start (F : SeedFam P_priv I pSite) (A_pass : ℝ)
    (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (st0 : GlobalStageState H.L)
    (hnum : InstallNumerics P H (stdScales H (swCord I.B 4096) (swSep P.q)))
    (ht : H.clock s ≤ schedTstar I.B) (hsw : H.clock 0 ≤ swClock I.B 4096)
    (hcov : InstallCover H.L (stdScales H (swCord I.B 4096) (swSep P.q)) (outIndex H s)
      st0.terminalSet) :
    MetricSweep (sched F A_pass signOf s) ω (fun _ => ⟨false, none⟩) st0 I.B 4096 where
  hs := s.isLt
  num := hnum
  small := hsw
  cap := fun _ => le_rfl
  overlap := by
    intro x
    refine ⟨Finset.univ.filter fun k => x ∈ I.nbhd s k (stRalarm H s.val), ?_, ?_⟩
    · have h1 := testR_side ht
      have h2 := stRalarm_le H s.val
      have h3 : stRalarm H s.val ≤ testR H s.val I.B + side H s.val := by unfold testR at *; omega
      exact (I.nbhd_overlap (s := s) ht h3 x).trans schedNc_eq.le
    · rintro k ⟨y, hy, hxy⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_enl.2 ⟨y, ?_, ?_⟩⟩
      · exact (I.cfg_Qtile s k false) ▸ hy
      · rw [torusLinfDist_symm]; exact hxy
  nodup := (sched_valid F A_pass signOf s).order_nodup
  alarm := fun _ _ ha => by cases ha
  cover := hcov

end Start

/-- **The data at the start of a stage from the entering family**, with one `λ` and one clock for all
smallness conditions. `C_L`: constant of the form error, `ε_L = C_L t^(aStar/2)`. -/
theorem exists_stageStart (P₀ : ScaleParams) (B₀ : ℕ) (A_pass : ℝ) (hA : 1 ≤ A_pass)
    (hCsp₀ : 0 ≤ P₀.C_sp) {C_L : ℝ} (hC_L : 0 < C_L) :
    ∃ ℓ t₀ : ℝ, 0 < ℓ ∧ 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P),
      P.c_r = P₀.c_r → P.C_r = P₀.C_r → P.c_A = P₀.c_A → P.C_A = P₀.C_A → P.C_met = P₀.C_met →
      P.C_sp = P₀.C_sp → P.d_col = P₀.d_col → P.Nc = P₀.Nc →
      (1 + (P.C_r + P.C_r / P.c_A)) / min P.c_A 1 ≤ A_pass →
      (2 * P.C_sp + 1) / min P.c_A 1 ≤ A_pass → H.lam ≤ ℓ →
      ∀ (Ic : Incl P) (π : Par) (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
        (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
        (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (I : SchedInp P H)
        (pSite : PrivCoord → Torus3D H.L) (F : SeedFam P_priv I pSite)
        (Qx : FamPred H PrivCoord PrivVal) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
        (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ) (Rv η : ℝ),
        I.B = B₀ → H.clock s ≤ t₀ → CoordSmall P H η → SweepRoomSmall P H (P.C_r + 1) Rv →
        (∀ k aux, TileSmall (I.cfg s k aux) A_pass (P.C_A + 3) ∧ ConvSmall (I.cfg s k aux) Rv η ∧
          ConvSmall (I.cfg s k aux) Rv (2 * η)) →
        4 * η ≤ (1 - π.τ) / 2 * gapMin P → SweepSmall P H →
        InstallNumerics P H (stdScales H (swCord I.B 4096) (swSep P.q)) →
        H.clock 0 ≤ swClock I.B 4096 →
        bufC Ic π (swCord I.B 4096) (swSep P.q) (ExtraQ π Qx) s ω st_in prevCuts →
        ∃ (hC : 0 ≤ schedC I.B) (hCD : 0 ≤ rowCD P) (hA0 : 0 ≤ A_pass) (hCsp : 0 ≤ P.C_sp)
          (c : SiteConst),
          (∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) →
            StageStart F A_pass stageSign s ω (st_in E) (rowCD P) (P.C_r + 1) Rv η hC hCD hA0 hCsp
              (fullOmegaTrueSign ω) (planSign ω s) (planSign ω (s + 1)) (fullOmegaTrueSign ω) c
              (C_L * formClk (H.clock s))) ∧
          C_L * formClk (H.clock s) ≤ H.clock s ^ Freedman.kPar ∧
          C_L * formClk (H.clock s) ≤ 1 / 2 ∧
          ∀ k aux, FormSmall (I.cfg s k aux) c.εc (C_L * formClk (H.clock s)) := by
  have hA0 : 0 ≤ A_pass := zero_le_one.trans hA
  have hC₀ : 0 ≤ schedC B₀ := zero_le_one.trans (one_le_schedC B₀)
  have hCr := (C_r_pos P₀).le
  obtain ⟨t₁, h1, -, hrow⟩ := exists_rowSmall P₀ (schedC B₀) A_pass hC₀ hA0 hCsp₀
  obtain ⟨t₂, h2, hclk⟩ := exists_tileClock P₀.d_col P₀.Nc (schedC B₀) A_pass P₀.hd_col_pos hC₀ hA0
  obtain ⟨ℓ, t₃, hℓ, h3, hfit⟩ := GapBIn.exists_siteFit_kernel P₀.C_r P₀.c_A C_L 1 hCr P₀.hcA_pos
    hC_L one_pos
  obtain ⟨t₄, h4, hform⟩ := GapARetry.exists_formClk C_L hC_L.le
  refine ⟨min ℓ (min 1 (1 / (4 * (P₀.C_r + 1)))), min (min t₁ t₂) (min (min t₃ t₄) (schedTstar B₀)),
    lt_min hℓ (lt_min one_pos (by positivity)),
    lt_min (lt_min h1 h2) (lt_min (lt_min h3 h4) (schedTstar_pos B₀)), ?_⟩
  intro P H e1 e2 e3 e4 e5 e6 e7 e8 hAg hAw hl Ic π PrivCoord _ _ PrivVal _ _ P_priv I pSite F Qx ω s
    st_in prevCuts Rv η hIB hs hcs hrm hsm hη hsw hnum hsc hin
  subst hIB
  have hl2 := hl.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at hl2
  have hl1 : H.lam ≤ 1 := hl.trans ((min_le_right _ _).trans (min_le_left _ _))
  have k1 := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have k2 := hs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have k3 := hs.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have k4 := hs.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have k5 := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCsp : 0 ≤ P.C_sp := by rw [e6]; exact hCsp₀
  obtain ⟨c, hc, -⟩ := hfit P H s.val e2 e3 (hl.trans (min_le_left _ _)) k3
  obtain ⟨g1, g2⟩ := hform _ (H.clock_pos s) k4
  have hf0 : 0 ≤ C_L * formClk (H.clock s) :=
    mul_nonneg hC_L.le (Real.rpow_nonneg (H.clock_pos s).le _)
  refine ⟨hC₀, rowCD_nn P, hA0, hCsp, c, fun E hE hn => ?_, g1, g2, fun k aux =>
    GapARetry.formSmall_of_fit _ hc hf0 g2 g1 g1⟩
  have hB := (hin.1.1 E hE hn).1
  have hT : SweepTruth (sched F A_pass stageSign s) ω (st_in E) (planSign ω s) (planSign ω (s + 1))
      (fullOmegaTrueSign ω) :=
    sweepTruth_of_entry _ ω hsw hB.buf (fun _ _ => rfl) (seedReads_sched F A_pass stageSign s ω)
      (hin.1.2.sign_cons E hE hn) (hin.2.aux E hE hn)
  exact
    { stage :=
        { row := hrow P H s.val hCsp e1 e2 e3 e4 e5 e6 k1
          clock := k5
          tile := hclk P _ e7 e8 (H.clock_pos s) k2
          A_ge := hA
          A_diag := hAg
          A_pair := hAw
          lam := hl1
          lam_r := by rw [e2]; linarith
          shift := rowCD_ge H s.val hl1
          coord := hcs
          room := hrm
          small := hsm
          legal := hB.buf.legal
          stage := hB.buf.stage_eq
          sites := stageSites_of_buffered hB.buf (coordMargin_Bf Ic π s hη) (hin.1.2.clock_eq E hE hn)
            hT.entry_aux }
      truth := hT
      metric := ⟨_, _, _, metricSweep_start F A_pass stageSign s ω (st_in E) hnum k5 hsc hB.met⟩
      fit := hc }

/-- **One `C_pre` for all parameters with the same constants**, chosen before `q`, `σ` and the clocks. -/
theorem exists_cPre_const (P₀ : ScaleParams) :
    ∃ C₀ : ℝ, ∀ C_pre ≥ C₀, ∀ P : ScaleParams, P.c_r = P₀.c_r → P.c_A = P₀.c_A →
      P.c_broad = P₀.c_broad → P.C_A = P₀.C_A → P.C_r = P₀.C_r → P.C_met = P₀.C_met →
      P.C_sp = P₀.C_sp → P.C_sharp = P₀.C_sharp → CpreIn P C_pre := by
  obtain ⟨C₀, h⟩ := GapARetry.exists_cPre P₀.c_r P₀.c_A P₀.c_broad P₀.C_A P₀.C_r P₀.C_met P₀.C_sp
    P₀.C_sharp P₀.hcr_pos P₀.hcA_pos P₀.hcbroad_pos
  exact ⟨C₀, fun C hC P e1 e2 e3 e4 e5 e6 e7 e8 =>
    h C hC P e1.ge e2.ge e3.ge e4.le e5.le e6.le e7.le e8.le⟩

end

end Anderson3D.OrdinaryTile.GapAPre
