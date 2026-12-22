import Anderson3D.GapBIn29
import Anderson3D.GapAJoinBand

/-!
# Part B: `KernelRecords` for the schedule `sched`, in the form of `JoinIn.forms`

* `kernelRecords_sched`: from the inputs of `rows_sched`, the conversion constants `c` and two scalar
  conditions.
* `exists_kernel_sched`: the scalar condition on the records holds below one clock, chosen before the
  horizon.
* `exists_siteFit_kernel`: conversion constants with `SiteFit` and the scalar condition on `c`, for
  small `λ` and clock.
-/

namespace Anderson3D.GapBIn

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapALegalForm Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.GapAJoin Anderson3D.Multiscale
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK
open AndersonTools

noncomputable section

section Concrete

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool)
  (s : Fin H.m) (ω : FullOmega H.L H.m PrivCoord PrivVal)
  (d : ∀ k, TileDecision (sched F A_pass signOf s) k) (st0 : GlobalStageState H.L)

/-- **`KernelRecords` for the concrete schedule**, from the inputs of `rows_sched`. `hker` and `hηc`
are the scalar conditions; `exists_kernel_small` and `exists_siteFit_kernel` give them. -/
theorem kernelRecords_sched {hC : 0 ≤ schedC I.B} {hA0 : 0 ≤ A_pass} {hCsp : 0 ≤ P.C_sp}
    {Bf : StageBuffers P H} {Rv η e : ℝ} {B N : ℕ} {τ τ' hz ηs : Torus3D H.L → Bool} {c : SiteConst}
    (hS : RowSmall (rowParOf P (schedC I.B) (rowCD P) A_pass hC (rowCD_nn P) hA0) CH_nn hCsp
      (clkOf H s.val))
    (ht : H.clock s.val ≤ schedTstar I.B) (hA : 1 ≤ A_pass)
    (hAg : (1 + (P.C_r + P.C_r / P.c_A)) / min P.c_A 1 ≤ A_pass)
    (hAw : (2 * P.C_sp + 1) / min P.c_A 1 ≤ A_pass)
    (hlam : H.lam ≤ 1) (hhalf : 4 * H.lam * (P.C_r + 1) ≤ 1)
    (hcs : CoordSmall P H η) (hrm : SweepRoomSmall P H (P.C_r + 1) Rv)
    (hsm : ∀ k aux, TileSmall (I.cfg s k aux) A_pass (P.C_A + 3) ∧ ConvSmall (I.cfg s k aux) Rv η ∧
      ConvSmall (I.cfg s k aux) Rv (2 * η))
    (hb : BufferedLegal P H Bf s.val ηs st0) (hm : CoordMargin Bf s.val η)
    (hck : ∀ v ∈ st0.activeSet, (st0.site v).clockIdx = s.val)
    (hT : SweepTruth (sched F A_pass signOf s) ω st0 τ τ' hz)
    (hCm : TrialsCommitted (sched F A_pass signOf s) ω d st0)
    (hSound : ∀ j (hj : j < (sched F A_pass signOf s).order.length),
      GapLoc.TileSound (sched F A_pass signOf s) ω (prefixAccM (sched F A_pass signOf s) ω d st0 j)
        (sched F A_pass signOf s).order[j] (d (sched F A_pass signOf s).order[j]))
    (hM : MetricSweep (sched F A_pass signOf s) ω d st0 B N)
    (hc : SiteFit P H s.val c e) (hηc : 18 * c.ηc (H.clock s.val) ≤ capGain P.w P.ρ_shift)
    (hker : ((4096 : ℕ) : ℝ) *
        kerε (rowK (rowParOf P (schedC I.B) (rowCD P) A_pass hC (rowCD_nn P) hA0) (clkOf H s.val))
          (rowR (rowParOf P (schedC I.B) (rowCD P) A_pass hC (rowCD_nn P) hA0) CH_nn hCsp
            (clkOf H s.val)) (H.clock s.val) +
        farδ (kerC (rowK (rowParOf P (schedC I.B) (rowCD P) A_pass hC (rowCD_nn P) hA0)
            (clkOf H s.val)) A_pass hA0 (rhoStep P) (rhoStep_lt P))
          (rowK (rowParOf P (schedC I.B) (rowCD P) A_pass hC (rowCD_nn P) hA0) (clkOf H s.val)).ν
          (H.clock s.val ^ (-6 : ℝ))
          (rowK (rowParOf P (schedC I.B) (rowCD P) A_pass hC (rowCD_nn P) hA0) (clkOf H s.val)).N 4096 ≤
        capGain P.w P.ρ_shift * (1 - P.ρ_shift) ^ 2 / 16) :
    KernelRecords P st0 (sweepN (sched F A_pass signOf s) d)
      (sweepSeq (sched F A_pass signOf s) ω d st0) (c.ηc (H.clock s.val)) := by
  have hV := sched_valid F A_pass signOf s
  have hleg := hb.legal
  have h0 := stageSites_of_buffered hb hm hck hT.entry_aux
  have hD := rowCD_ge H s.val hlam
  have hst : st0.t = H.clock s.val := by rw [hleg.t_eq, hb.stage_eq]
  have hI := runInputs_sched F A_pass signOf s ω d st0 hS ht hA hAg hAw hlam hhalf hD hcs hrm hsm hleg
    hb.stage_eq h0 hT hCm hSound hM
  have hfit := fun k aux => trialFits_sched A_pass s hlam hhalf hD hS k aux (hsm k aux).1
    (hsm k aux).2.1 (hsm k aux).2.2
  have ht0 := H.clock_pos s.val
  have ht1 := H.clock_le_one s.val
  have hrS : ∀ i ∈ st0.activeSet, ‖(st0.site i).rStored‖ ≤ c.Cr := fun i hi => by
    have h1 := hleg.stored_prec i hi
    have h2 := (hleg.r_bounds i hi).2.2
    have h3 : st0.t ^ (5000 : ℕ) ≤ 1 := by rw [hst]; exact pow_le_one₀ ht0.le ht1
    have h4 := norm_sub_norm_le (st0.site i).rStored (st0.site i).rExact
    linarith [hc.Cr]
  have hD0 := siteData_of_legal hleg c hc.Ma (by linarith [hc.Cr]) hc.m hrS
    (fun i hi => (hleg.stored_prec i hi).trans (by rw [hst]; exact hc.e_ge))
  rw [hst] at hD0
  have hMa := (reportMag_le_lam H (s.val + 1)).trans hc.Ma
  have hE := sweepSeq_ends τ τ' hz hMa hV hT hCm hst hD0
  have hP := sweepSeq_path τ τ' hz hMa hV hT hCm hD0
  have hce : 0 ≤ c.e := (pow_nonneg ht0.le _).trans hc.e_ge
  have hcMa : 0 ≤ c.Ma := (lam_nonneg' H).trans hc.Ma
  have hcCr : 0 ≤ c.Cr := by have := hc.Cr; have := P.hcr_pos; have := P.hcr_le; linarith
  have hcm := c.m_pos
  have hη0 : 0 ≤ c.ηc (H.clock s.val) := by unfold SiteConst.ηc convA; positivity
  have hρ1 := P.hρ_lt1
  have hρ0 := P.hρ_lo
  have hw2 : P.w ≤ 1 / 2 := by linarith [P.hw_lt_quarter]
  have hg1 := capGain_le P.hw_pos hw2 hρ1
  set p := rowParOf P (schedC I.B) (rowCD P) A_pass hC (rowCD_nn P) hA0 with hp
  have hg0 : 0 ≤ (rowR p CH_nn hCsp (clkOf H s.val)).g :=
    div_nonneg (add_nonneg (rowΛ_nn p _) (rowK p (clkOf H s.val)).hCρ) p.m₀_pos.le
  refine kernelRecords_of_run hw2 hV hT hCm hA hA0 hg0
    (max_le (hS.green.trans hAg) (hS.pass.trans hAw)) hcs hrm h0 (fun k => hfit k false)
    (fun k => hfit k true) hSound hI hE hP hη0 hleg.shifted_cap (sched_runK0_sub F A_pass signOf s d)
    (sched_runQ0_overlap F A_pass signOf s d ht) (sched_runQ0_far F A_pass signOf s d) ?_
  refine kernel_scalar hη0 (by linarith) hρ1 ?_ (by linarith) hηc hker
  have h1 := kerε_nn (rowK p (clkOf H s.val)) (rowR p CH_nn hCsp (clkOf H s.val)) hg0 ht0.le
  have h2 : 0 ≤ farδ (kerC (rowK p (clkOf H s.val)) A_pass hA0 (rhoStep P) (rhoStep_lt P))
      (rowK p (clkOf H s.val)).ν (H.clock s.val ^ (-6 : ℝ)) (rowK p (clkOf H s.val)).N 4096 := by
    have h3 := kerC_nn (rowK p (clkOf H s.val)) A_pass hA0 (rhoStep P) (rhoStep_lt P)
    have h4 := (rowK p (clkOf H s.val)).Z_pos
    have h5 := (rowK p (clkOf H s.val)).hN
    unfold farδ; positivity
  positivity

end Concrete

/-- **`KernelRecords` of a sweep, below one clock chosen before the horizon.** The clock depends on
`c_r`, `C_r`, `c_A`, `C_A`, `C_met`, `C_sp`, `ρ_shift`, `w`, on the test radius `B₀` and on `A_pass`. -/
theorem exists_kernel_sched (P₀ : ScaleParams) (B₀ : ℕ) (A_pass : ℝ) (hA : 1 ≤ A_pass)
    (hCsp₀ : 0 ≤ P₀.C_sp) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ (P : ScaleParams) (H : HorizonConfig P),
      P.c_r = P₀.c_r → P.C_r = P₀.C_r → P.c_A = P₀.c_A → P.C_A = P₀.C_A → P.C_met = P₀.C_met →
      P.C_sp = P₀.C_sp → P.ρ_shift = P₀.ρ_shift → P.w = P₀.w →
      (1 + (P.C_r + P.C_r / P.c_A)) / min P.c_A 1 ≤ A_pass →
      (2 * P.C_sp + 1) / min P.c_A 1 ≤ A_pass → H.lam ≤ 1 → 4 * H.lam * (P.C_r + 1) ≤ 1 →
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
        ∀ (c : SiteConst) (e : ℝ), SiteFit P H s.val c e →
          18 * c.ηc (H.clock s.val) ≤ capGain P.w P.ρ_shift →
          KernelRecords P st0 (sweepN (sched F A_pass signOf s) d)
            (sweepSeq (sched F A_pass signOf s) ω d st0) (c.ηc (H.clock s.val)) := by
  have hA0 : 0 ≤ A_pass := zero_le_one.trans hA
  have hC₀ : 0 ≤ schedC B₀ := zero_le_one.trans (one_le_schedC B₀)
  have hρ1 := P₀.hρ_lt1
  have hgain : 0 < capGain P₀.w P₀.ρ_shift :=
    capGain_pos P₀.hw_pos (by linarith [P₀.hw_lt_quarter]) P₀.hρ_lo hρ1
  have hε : 0 < capGain P₀.w P₀.ρ_shift * (1 - P₀.ρ_shift) ^ 2 / 16 := by
    have : 0 < 1 - P₀.ρ_shift := by linarith
    positivity
  obtain ⟨t₁, h0, h1, h⟩ := exists_rowSmall P₀ (schedC B₀) A_pass hC₀ hA0 hCsp₀
  obtain ⟨t₂, h2, hk⟩ := exists_kernel_small
    (rowParOf P₀ (schedC B₀) (rowCD P₀) A_pass hC₀ (rowCD_nn P₀) hA0) CH_nn hCsp₀ A_pass hA0
    (rhoStep P₀) (rhoStep_lt P₀) hε
  refine ⟨min (min t₁ t₂) (schedTstar B₀), lt_min (lt_min h0 h2) (schedTstar_pos B₀),
    ((min_le_left _ _).trans (min_le_left _ _)).trans h1, ?_⟩
  intro P H e1 e2 e3 e4 e5 e6 e7 e8 hAg hAw hlam hhalf PrivCoord _ _ PrivVal _ _ P_priv I pSite F signOf
    s ω d st0 Bf Rv η B N τ τ' hz ηs hIB hs hcs hrm hsm hb hm hck hT hCm hSound hM c e hc hηc
  subst hIB
  have ht : H.clock s.val ≤ schedTstar I.B := hs.trans (min_le_right _ _)
  have ht12 := hs.trans (min_le_left _ _)
  have hCsp : 0 ≤ P.C_sp := by rw [e6]; exact hCsp₀
  have hS := h P H s.val hCsp e1 e2 e3 e4 e5 e6 (ht12.trans (min_le_left _ _))
  have hp : rowParOf P (schedC I.B) (rowCD P) A_pass hC₀ (rowCD_nn P) hA0 =
      rowParOf P₀ (schedC I.B) (rowCD P₀) A_pass hC₀ (rowCD_nn P₀) hA0 := by
    have hD : rowCD P = rowCD P₀ := by unfold rowCD cShift cAux; rw [e2, e4]
    unfold rowParOf
    simp only [e1, e2, e3, e4, e5, hD]
  have hr : rhoStep P = rhoStep P₀ := by unfold rhoStep; rw [e7]
  refine kernelRecords_sched F A_pass signOf s ω d st0 hS ht hA hAg hAw hlam hhalf hcs hrm hsm hb hm hck
    hT hCm hSound hM hc hηc ?_
  rw [e7, e8]
  have key : ∀ (p : RowPar) (x ρ : ℝ) (hx : 0 ≤ x) (hρ : ρ < 1),
      p = rowParOf P₀ (schedC I.B) (rowCD P₀) A_pass hC₀ (rowCD_nn P₀) hA0 → x = P₀.C_sp →
      ρ = rhoStep P₀ → RowSmall p CH_nn hx (clkOf H s.val) →
      ((4096 : ℕ) : ℝ) * kerε (rowK p (clkOf H s.val)) (rowR p CH_nn hx (clkOf H s.val))
          (H.clock s.val) +
        farδ (kerC (rowK p (clkOf H s.val)) A_pass hA0 ρ hρ) (rowK p (clkOf H s.val)).ν
          (H.clock s.val ^ (-6 : ℝ)) (rowK p (clkOf H s.val)).N 4096 ≤
        capGain P₀.w P₀.ρ_shift * (1 - P₀.ρ_shift) ^ 2 / 16 := by
    rintro p x ρ hx hρ rfl rfl rfl hR
    exact hk (clkOf H s.val) (ht12.trans (min_le_right _ _)) hR
  exact key _ _ _ hCsp (rhoStep_lt P) hp e6 hr hS

/-- **Conversion constants for both scalar conditions**, for small `λ` and clock: `SiteFit` with the
error of `JoinIn.forms` and `18 η_c ≤ g`. -/
theorem exists_siteFit_kernel (Cr cA C_e g : ℝ) (hCr : 0 ≤ Cr) (hcA : 0 < cA) (hCe : 0 < C_e)
    (hg : 0 < g) :
    ∃ ℓ t₀ : ℝ, 0 < ℓ ∧ 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P) (s : ℕ), P.C_r = Cr →
      P.c_A = cA → H.lam ≤ ℓ → H.clock s ≤ t₀ →
      ∃ c : SiteConst, SiteFit P H s c (C_e * formClk (H.clock s)) ∧ 18 * c.ηc (H.clock s) ≤ g := by
  obtain ⟨ℓ, t₀, h1, h2, h⟩ := exists_siteFit Cr cA C_e hCr hcA hCe
  refine ⟨min (min ℓ 1) (g * cA / (18 * 8 * (Cr + 1))),
    min t₀ (g * cA / (18 * 2 * (2 * Cr + 4 + 2 * (Cr + 1) ^ 2))), by positivity, by positivity, ?_⟩
  intro P H s e1 e2 hl ht
  obtain ⟨c, hc, c1, c2, c3, c4⟩ := h P H s e1 e2 (hl.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (ht.trans (min_le_left _ _))
  refine ⟨c, hc, ?_⟩
  have ht0 := H.clock_pos s
  have hlam := lam_nonneg' H
  have hl1 : H.lam ≤ 1 := hl.trans ((min_le_left _ _).trans (min_le_right _ _))
  have a1 := hl.trans (min_le_right _ _)
  have a2 := ht.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at a1 a2
  have he : H.clock s ^ (5000 : ℕ) ≤ H.clock s := pow_le_of_le_one ht0.le (H.clock_le_one s) (by norm_num)
  have he0 : 0 ≤ H.clock s ^ (5000 : ℕ) := pow_nonneg ht0.le _
  have b1 : (2 * H.lam + 2 * (Cr + 1)) * H.clock s ^ (5000 : ℕ) ≤ (2 * Cr + 4) * H.clock s :=
    mul_le_mul (by linarith) he he0 (by linarith)
  unfold SiteConst.ηc convA
  rw [c1, c2, c3, c4, e1, e2, mul_div_assoc', div_le_iff₀ hcA]
  nlinarith

end

end Anderson3D.GapBIn
