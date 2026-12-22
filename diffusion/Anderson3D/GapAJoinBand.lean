import Anderson3D.GapAJoinStage
import Anderson3D.GapAExec2B2

/-!
# The first-reset input at the band parameters, below one clock

`band_sweepEnd`: for the parameters `mkMultiscaleScaleParams` and given `C_e`, `C₀`, `C_D` there are a
constant `Cx` and a clock `t₀`, both chosen before `σ` and the horizon, such that the field `sweepEnd`
of `StageIn` holds for `Cθ ≥ Cx` and `H.clock 0 ≤ t₀`. The constants of the conclusion are
`M_G = coreMG joinΛ c_A C_r`, `κ_sw = kappaSw q`, `ρ_sw = rhoMid - capGain / 4`, `C₁ = 10 C_e`.
`band_sigma`: a `σ`-threshold which gives the clock condition for every horizon.
`exists_siteFit`: the conversion constants of `SiteFit`, explicit.
-/

namespace Anderson3D.GapAJoin

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapALegalForm Anderson3D.Buf0 Anderson3D.GapAReset2
open Anderson3D.GapA.Exec Anderson3D.GapCLegal Anderson3D.FullAssemblyRepaired3
open Anderson3D.Stage0Discharge Anderson3D.GapCForm
open Anderson3D.Multiscale Anderson3D.Multiscale.MasterRepair3
open AndersonTools

noncomputable section

/-! ## 1. The conversion constants -/

/-- **`SiteFit` for small `λ` and clock.** The thresholds depend on `C_r`, `c_A`, `C_e` only. -/
theorem exists_siteFit (Cr cA C_e : ℝ) (hCr : 0 ≤ Cr) (hcA : 0 < cA) (hCe : 0 < C_e) :
    ∃ ℓ t₀ : ℝ, 0 < ℓ ∧ 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P) (s : ℕ), P.C_r = Cr →
      P.c_A = cA → H.lam ≤ ℓ → H.clock s ≤ t₀ →
      ∃ c : SiteConst, SiteFit P H s c (C_e * formClk (H.clock s)) ∧ c.Ma = H.lam ∧
        c.Cr = P.C_r + 1 ∧ c.m = P.c_A ∧ c.e = H.clock s ^ (5000 : ℕ) := by
  have hM : 0 < 2 * Cr + 4 := by linarith
  refine ⟨1 / (4 * (Cr + 1)), min (cA / (4 * (2 * Cr + 4))) (C_e * cA / (6 * (2 * Cr + 4))),
    by positivity, by positivity, ?_⟩
  intro P H s h1 h2 hl ht
  have ht0 := H.clock_pos s
  have ht1 := H.clock_le_one s
  have hlam := lam_nonneg' H
  have hx := formClk_pos ht0
  have hlf : 2 * H.lam * (Cr + 1) ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hl; linarith
  have hl1 : H.lam ≤ 1 := hl.trans (by rw [div_le_one (by positivity)]; linarith)
  have a1 : (2 * Cr + 4) * H.clock s ≤ cA / 4 := by
    have h := ht.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have a2 : 6 * (2 * Cr + 4) * H.clock s ≤ C_e * cA := by
    have h := ht.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have hef : H.clock s ≤ formClk (H.clock s) := by
    have h := Real.rpow_le_rpow_of_exponent_ge ht0 ht1
      (show Freedman.aStarPar / 2 ≤ 1 by unfold Freedman.aStarPar Freedman.sPar; norm_num)
    rwa [Real.rpow_one] at h
  have he2 : H.clock s ^ (5000 : ℕ) ≤ H.clock s * H.clock s := by
    calc H.clock s ^ (5000 : ℕ) ≤ H.clock s ^ (2 : ℕ) := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
      _ = _ := sq _
  have he0 : 0 ≤ H.clock s ^ (5000 : ℕ) := pow_nonneg ht0.le _
  have he1 : H.clock s ^ (5000 : ℕ) ≤ H.clock s := he2.trans (by nlinarith)
  have hA : convA H.lam (Cr + 1) (H.clock s ^ (5000 : ℕ)) ≤ (2 * Cr + 4) * H.clock s ^ (5000 : ℕ) := by
    unfold convA; exact mul_le_mul_of_nonneg_right (by linarith) he0
  have hA0 : 0 ≤ convA H.lam (Cr + 1) (H.clock s ^ (5000 : ℕ)) := by unfold convA; positivity
  have hA1 : convA H.lam (Cr + 1) (H.clock s ^ (5000 : ℕ)) ≤ cA / 4 :=
    hA.trans ((mul_le_mul_of_nonneg_left he1 hM.le).trans a1)
  let c : SiteConst :=
    { Ma := H.lam
      Cr := Cr + 1
      m := cA
      e := H.clock s ^ (5000 : ℕ)
      m_pos := hcA
      small := by linarith
      flip := by linarith }
  refine ⟨c, ⟨le_rfl, by rw [h1], h2.ge, le_rfl, ?_⟩, rfl, by rw [h1], h2.symm, rfl⟩
  change (1 + 2 * convA H.lam (Cr + 1) (H.clock s ^ (5000 : ℕ)) / cA) ^ 2 - 1 ≤ _
  obtain ⟨x, hxd⟩ : ∃ x, x = 2 * convA H.lam (Cr + 1) (H.clock s ^ (5000 : ℕ)) / cA := ⟨_, rfl⟩
  rw [← hxd]
  have hx0 : 0 ≤ x := by rw [hxd]; positivity
  have hx1 : x ≤ 1 := by rw [hxd, div_le_one hcA]; linarith
  have hx2 : 3 * x ≤ C_e * formClk (H.clock s) := by
    have h3 : 3 * x * cA ≤ C_e * formClk (H.clock s) * cA := by
      have h4 : 3 * x * cA = 6 * convA H.lam (Cr + 1) (H.clock s ^ (5000 : ℕ)) := by
        rw [hxd]; field_simp; ring
      rw [h4]
      calc 6 * convA H.lam (Cr + 1) (H.clock s ^ (5000 : ℕ))
          ≤ 6 * ((2 * Cr + 4) * (H.clock s * H.clock s)) := by
            linarith [mul_le_mul_of_nonneg_left he2 hM.le]
        _ = 6 * (2 * Cr + 4) * H.clock s * H.clock s := by ring
        _ ≤ C_e * cA * H.clock s := mul_le_mul_of_nonneg_right a2 ht0.le
        _ ≤ C_e * cA * formClk (H.clock s) := mul_le_mul_of_nonneg_left hef (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_right h3 hcA
  nlinarith

/-! ## 2. The band -/

section Band

variable {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q)
  (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc)

/-- **`StageIn.sweepEnd` for the band parameters**, with one constant `Cx` and one clock `t₀` chosen
before `σ` and the horizon. -/
theorem band_sweepEnd (C_e C₀ C_D : ℝ) (hCe : 0 ≤ C_e) (hC₀ : 1 ≤ C₀) (hCD : 0 ≤ C_D) :
    ∃ Cx t₀ : ℝ, 5 ≤ Cx ∧ 0 < t₀ ∧ ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b),
      let P := mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt
      ∀ (H : HorizonConfig P), H.clock 0 ≤ t₀ →
        ∀ (I : Incl P) (π : Par) (C_ord c_o α Cθ : ℝ) (PrivCoord : Type) (PrivVal : PrivCoord → Type)
          (Qx : FamPred H PrivCoord PrivVal) (D : ExecDataM P H PrivCoord PrivVal)
          (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
          (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ),
          α ≤ Freedman.aStarPar / 2 → Cx ≤ Cθ → 8 ≤ Cθ * Real.sqrt q →
          SigmaSmall P H π → AllRooms P H I π s (budget3 H α Cθ s) →
          InstallNumerics P H (stdScales H C_ord c_o) →
          SchedOK D ω s → bufC I π C_ord c_o (ExtraQ π Qx) s ω st_in prevCuts →
          (∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
            TrialsCommitted (D.sched s) ω (D.dec ω s st_in E) (st_in E)) →
          (∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
            JoinIn (D.sched s) ω (D.dec ω s st_in E) (st_in E) (stdScales H C_ord c_o)
              (P.C_r + P.C_r / P.c_A) ((BfSplice P H I π s).C_broad s)
              (C_e * formClk (H.clock s))) →
          ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
            Nonempty (SweepEndIn P H I π (stdScales H C_ord c_o) s (st_in E)
              (execSweepStateM D ω s st_in E) (coreMG joinΛ P.c_A P.C_r) joinΛ
              (P.C_r + P.C_r / P.c_A) (kappaSw q)
              (rhoMid P - capGain P.w P.ρ_shift / 4) (10 * C_e) C₀ C_D (budget3 H α Cθ s)) := by
  have hq0 : 0 < q := by linarith
  let P₀ := mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc (stage0SigmaThresh a b / 2)
    (half_pos (stage0SigmaThresh_pos ha hab hb)) (half_lt_self (stage0SigmaThresh_pos ha hab hb))
  have hgain : 0 < capGain P₀.w P₀.ρ_shift :=
    capGain_pos P₀.hw_pos (by linarith [P₀.hw_lt_quarter]) (by linarith [P₀.hρ_lo]) P₀.hρ_lt1
  have hκ0 : 0 ≤ kappaSw q := by
    have := Real.rpow_nonneg hq0.le (1 - Freedman.deltaPar); unfold kappaSw; positivity
  obtain ⟨C_b, hCb, Hc⟩ := stage_sweepEnd P₀.c_r P₀.c_A P₀.C_A P₀.M_aux P₀.C_r P₀.C_met P₀.C_sp
    P₀.C_broad C₀ C_D (kappaSw q) (capGain P₀.w P₀.ρ_shift / 4) C_e (10 * C_e) (10 * C_e + 1)
    P₀.hcr_pos P₀.hcA_pos (P₀.hcA_pos.le.trans P₀.hcA_le) P₀.hMaux_pos.le
    (P₀.hcr_pos.le.trans P₀.hcr_le) P₀.hCmet_pos.le (zero_le_one.trans P₀.hCsp_ge1)
    (P₀.hcbroad_pos.le.trans P₀.hcbroad_le) hC₀ hCD hκ0 (kappaSw_lt hq0 hq_lt1) (by linarith) hCe
    le_rfl (by linarith)
  obtain ⟨t₁, ht₁, hrow⟩ := exists_rowClock q P₀.d_col Nc hq0 hq_lt1 P₀.hd_col_pos
  refine ⟨5 * C_b, min t₁ (sharpClock q (10 * C_e + 1)), by linarith,
    lt_min ht₁ (sharpClock_pos hq0 hq_lt1 (by linarith)), ?_⟩
  intro σ hσ0 hσ_lt P H hcl I π C_ord c_o α Cθ PrivCoord PrivVal Qx D ω s st_in prevCuts hα hCθ h8 hS hR
    hNum hO hin hcom hJ
  have hα1 : α ≤ rootExp := hα.trans (by
    unfold rootExp lagExp Freedman.aStarPar Freedman.sPar; norm_num)
  obtain ⟨-, b1, b2⟩ := budget_ok H hα1
    (hα.trans (by unfold Freedman.aStarPar Freedman.sPar; norm_num)) (zero_le_one.trans hCb)
    (by linarith : C_b ≤ Cθ) (show 2 * (4 : ℝ) ≤ Cθ * Real.sqrt q by linarith)
    (show (0 : ℝ) ≤ 4 by norm_num) hR
  exact Hc P H (rhoMid P - capGain P.w P.ρ_shift / 4) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    le_rfl (hcl.trans (min_le_right _ _)) le_rfl
    (by
      change P₀.ρ_shift - capGain P₀.w P₀.ρ_shift ≤
        P₀.ρ_shift - capGain P₀.w P₀.ρ_shift / 2 - capGain P₀.w P₀.ρ_shift / 4
      linarith)
    (by
      change P₀.ρ_shift - capGain P₀.w P₀.ρ_shift / 2 - capGain P₀.w P₀.ρ_shift / 4 +
        capGain P₀.w P₀.ρ_shift / 4 ≤ P₀.ρ_shift
      linarith)
    (weightRoom_multiscale ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt) le_rfl I π C_ord c_o α Cθ
    PrivCoord PrivVal Qx D ω s st_in prevCuts hα hCθ hS hR b1 b2 hNum
    (hrow P _ rfl rfl rfl (H.clock_pos s) (((GapC.clock_le_zero H s).trans hcl).trans (min_le_left _ _)))
    hO hin hcom hJ

end Band

/-- **The clock condition from `σ`**, for every horizon. -/
theorem band_sigma {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P), P.σ ≤ σ₀ → H.clock 0 ≤ t₀ :=
  ⟨Real.sqrt t₀ / 2, half_pos (Real.sqrt_pos.2 ht₀), fun _ H h =>
    GapC.clock_zero_le_of_sigma H ht₀.le h⟩

end

end Anderson3D.GapAJoin
