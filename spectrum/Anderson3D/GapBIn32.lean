import Anderson3D.GapBIn30

/-!
# Part B: the field `forms` of `JoinIn` from the energy records alone

`exists_forms_sched`: below one `λ` and one clock chosen before the horizon, the conversion constants
and the kernel records of `JoinIn.forms` exist for the schedule `sched`; the energy records are the only
form input left.
-/

namespace Anderson3D.GapBIn

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapALegalForm Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.GapAJoin Anderson3D.Multiscale
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK
open AndersonTools

noncomputable section

/-- **`JoinIn.forms` from the energy records**, below one `λ` and one clock chosen before the horizon. -/
theorem exists_forms_sched (P₀ : ScaleParams) (B₀ : ℕ) (A_pass : ℝ) (hA : 1 ≤ A_pass)
    (hCsp₀ : 0 ≤ P₀.C_sp) {C_e : ℝ} (hCe : 0 < C_e) :
    ∃ ℓ t₀ : ℝ, 0 < ℓ ∧ 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P),
      P.c_r = P₀.c_r → P.C_r = P₀.C_r → P.c_A = P₀.c_A → P.C_A = P₀.C_A → P.C_met = P₀.C_met →
      P.C_sp = P₀.C_sp → P.ρ_shift = P₀.ρ_shift → P.w = P₀.w →
      (1 + (P.C_r + P.C_r / P.c_A)) / min P.c_A 1 ≤ A_pass →
      (2 * P.C_sp + 1) / min P.c_A 1 ≤ A_pass → H.lam ≤ ℓ →
      ∀ (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord] (PrivVal : PrivCoord → Type)
        [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
        (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal) (I : SchedInp P H)
        (pSite : PrivCoord → Torus3D H.L) (F : SeedFam P_priv I pSite)
        (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
        (ω : FullOmega H.L H.m PrivCoord PrivVal)
        (d : ∀ k, TileDecision (sched F A_pass signOf s) k) (st0 : GlobalStageState H.L)
        (Bf : StageBuffers P H) (Rv η : ℝ) (B N : ℕ) (τ τ' hz ηs : Torus3D H.L → Bool),
        I.B = B₀ → H.clock s.val ≤ t₀ → CoordSmall P H η → SweepRoomSmall P H (P.C_r + 1) Rv →
        (∀ k aux, TileSmall (I.cfg s k aux) A_pass (P.C_A + 3) ∧ ConvSmall (I.cfg s k aux) Rv η ∧
          ConvSmall (I.cfg s k aux) Rv (2 * η)) →
        BufferedLegal P H Bf s.val ηs st0 → CoordMargin Bf s.val η →
        (∀ v ∈ st0.activeSet, (st0.site v).clockIdx = s.val) →
        SweepTruth (sched F A_pass signOf s) ω st0 τ τ' hz →
        TrialsCommitted (sched F A_pass signOf s) ω d st0 →
        (∀ j (hj : j < (sched F A_pass signOf s).order.length),
          GapLoc.TileSound (sched F A_pass signOf s) ω
            (prefixAccM (sched F A_pass signOf s) ω d st0 j)
            (sched F A_pass signOf s).order[j] (d (sched F A_pass signOf s).order[j])) →
        MetricSweep (sched F A_pass signOf s) ω d st0 B N →
        ∀ Chi m₀ : ℝ, EnergyRecords P st0 (sweepN (sched F A_pass signOf s) d)
          (sweepSeq (sched F A_pass signOf s) ω d st0) Chi m₀ (C_e * formClk (H.clock s.val)) →
        ∃ c : SiteConst, SiteFit P H s.val c (C_e * formClk (H.clock s.val)) ∧
          EnergyRecords P st0 (sweepN (sched F A_pass signOf s) d)
            (sweepSeq (sched F A_pass signOf s) ω d st0) Chi m₀ (C_e * formClk (H.clock s.val)) ∧
          KernelRecords P st0 (sweepN (sched F A_pass signOf s) d)
            (sweepSeq (sched F A_pass signOf s) ω d st0) (c.ηc (H.clock s.val)) := by
  have hCr := (C_r_pos P₀).le
  have hgain : 0 < capGain P₀.w P₀.ρ_shift :=
    capGain_pos P₀.hw_pos (by linarith [P₀.hw_lt_quarter]) P₀.hρ_lo P₀.hρ_lt1
  obtain ⟨t₁, h1, -, hk⟩ := exists_kernel_sched P₀ B₀ A_pass hA hCsp₀
  obtain ⟨ℓ, t₂, h2, h3, hf⟩ := exists_siteFit_kernel P₀.C_r P₀.c_A C_e _ hCr P₀.hcA_pos hCe hgain
  refine ⟨min ℓ (1 / (4 * (P₀.C_r + 1))), min t₁ t₂, by positivity, lt_min h1 h3, ?_⟩
  intro P H e1 e2 e3 e4 e5 e6 e7 e8 hAg hAw hl PrivCoord _ _ PrivVal _ _ P_priv I pSite F signOf s ω d
    st0 Bf Rv η B N τ τ' hz ηs hIB hs hcs hrm hsm hb hm hck hT hCm hSound hM Chi m₀ hEn
  have hl2 := hl.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hl2
  have hlam := lam_nonneg' H
  obtain ⟨c, hc, hη⟩ := hf P H s.val e2 e3 (hl.trans (min_le_left _ _)) (hs.trans (min_le_right _ _))
  refine ⟨c, hc, hEn, hk P H e1 e2 e3 e4 e5 e6 e7 e8 hAg hAw (by nlinarith) (by rw [e2]; linarith)
    PrivCoord PrivVal P_priv I pSite F signOf s ω d st0 Bf Rv η B N τ τ' hz ηs hIB
    (hs.trans (min_le_left _ _)) hcs hrm hsm hb hm hck hT hCm hSound hM c _ hc (by rw [e7, e8]; exact hη)⟩

end

end Anderson3D.GapBIn
