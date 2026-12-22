import Anderson3D.GapAExec2Stage
import Anderson3D.GapAExec2Sign
import Anderson3D.GapAReset2ExecM

/-!
# Part A: the sweep and the first reset of one stage, `Buf s → BufMid (s + 1)`

* `sweepEnd_A1`: at the sweep end `‖A - 1‖` is still below the entering buffer.
* `SweepEndIn`: what the row sweep and the geometry supply at one energy: the installation relation, a
  `PreResetCore` with the prescribed `θ₁, ψ₁, M_diag`, the lag bounds and the three rooms.
* `firstReset_point`: at one energy `BufB s → BufBMid (s + 1)` together with `midRoom`.
* `execM_bufMid`: the family statement for `ExecDataM`, from
  `bufC (ExtraQ π Qx) s` to `bufMidC (ExtraQm π C₁' Qmx) (s + 1)`.

Constants are fixed before the scale parameters, the horizon, the stage, the sample and the energy.
-/

namespace Anderson3D.GapA.Exec

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset
open Anderson3D.GapALegal Anderson3D.Buf0 Anderson3D.Multiscale Anderson3D.GapAReset2
open Anderson3D.GapCLegal Anderson3D.FullAssemblyRepaired3 Anderson3D.Stage0Discharge
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular FamAuxPending)
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. `A` at the sweep end -/

/-- The factor of a conversion is within `3 R λ` of `1`. -/
lemma conv_ell_sub {R : ℝ} (hR : 1 ≤ R) (hsm : R * H.lam ≤ 1 / 8) (s : ℕ) (e : SiteData)
    (hk : e.kind = .coupled) (hr : ‖e.rStored‖ ≤ R) (ha : |e.a| ≤ H.lam) :
    |(preconvertSite (H.clock s) e).ℓ - 1| ≤ 3 * (R * H.lam) := by
  have ht := H.clock_pos s
  have hl := lam_nonneg' H
  have htl := clock_le_lam_sq H s
  have hrn := norm_nonneg e.rStored
  have hR0 : 0 ≤ R := by linarith
  have h0 : (preconvertSite (H.clock s) e).ℓ = ‖Replay.A_coupled e.a (H.clock s) e.rStored‖ := by
    unfold preconvertSite; rw [ite_eq_left hk]
  have h1 : Replay.A_coupled e.a (H.clock s) e.rStored - 1 =
      2 * (e.a : ℂ) * e.rStored - (H.clock s : ℂ) * e.rStored ^ 2 := by
    unfold Replay.A_coupled; ring
  have h2 : ‖Replay.A_coupled e.a (H.clock s) e.rStored - 1‖ ≤ 3 * (R * H.lam) := by
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht]
    have ha1 : |e.a| * ‖e.rStored‖ ≤ H.lam * R := mul_le_mul ha hr hrn hl
    have ha2 : H.clock s * ‖e.rStored‖ ^ 2 ≤ H.lam ^ 2 * R ^ 2 :=
      mul_le_mul htl (pow_le_pow_left₀ hrn hr 2) (by positivity) (by positivity)
    have ha3 : (R * H.lam) ^ 2 ≤ R * H.lam := by nlinarith [mul_nonneg hR0 hl]
    have ha4 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [ha4]; nlinarith
  rw [h0]
  have h3 := abs_norm_sub_norm_le (Replay.A_coupled e.a (H.clock s) e.rStored) 1
  rw [norm_one] at h3
  exact h3.trans h2

section A1

variable {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s} {ω : Ω} {d : ∀ k, TileDecision sch k}
  {st0 : GlobalStageState H.L} {τ τ' η : Torus3D H.L → Bool}

/-- **`‖A - 1‖` at the sweep end stays below the entering buffer.** -/
theorem sweepEnd_A1 (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' η)
    (hC : TrialsCommitted sch ω d st0) {R C A : ℝ} (hB : EntryBox P H R st0) (hCR : C ≤ R)
    (hC0 : 0 ≤ C) (hA : 3 * (R * H.lam) ≤ A)
    (h0 : ∀ i ∈ st0.activeSet, ‖st0.siteA i - 1‖ ≤ A)
    (hr : ∀ i ∈ (sweepEndM sch ω d st0).activeSet, ‖((sweepEndM sch ω d st0).site i).rExact‖ ≤ C)
    (ha : ∀ i ∈ (sweepEndM sch ω d st0).activeSet, ((sweepEndM sch ω d st0).site i).kind = .coupled →
      |((sweepEndM sch ω d st0).site i).a| ≤ H.lam) :
    ∀ i ∈ (sweepEndM sch ω d st0).activeSet, ‖(sweepEndM sch ω d st0).siteA i - 1‖ ≤ A := by
  intro i hi
  have hl := lam_nonneg' H
  have hR0 : 0 ≤ R := hC0.trans hCR
  have hk : ((sweepEndM sch ω d st0).site i).kind ≠ .terminal := (Finset.mem_filter.1 hi).2
  by_cases hc : ((sweepEndM sch ω d st0).site i).kind = .coupled
  · have hAeq : (sweepEndM sch ω d st0).siteA i - 1 =
        2 * (((sweepEndM sch ω d st0).site i).a : ℂ) * ((sweepEndM sch ω d st0).site i).rExact -
          (H.clock (s + 1) : ℂ) * ((sweepEndM sch ω d st0).site i).rExact ^ 2 := by
      unfold GlobalStageState.siteA
      rw [ite_eq_left hc]
      change Replay.A_coupled _ (H.clock (s + 1)) _ - 1 = _
      unfold Replay.A_coupled; ring
    refine le_trans ?_ hA
    rw [hAeq]
    refine (norm_sub_le _ _).trans ?_
    have ht := H.clock_pos (s + 1)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht]
    have hri := (hr i hi).trans hCR
    have hrn := norm_nonneg ((sweepEndM sch ω d st0).site i).rExact
    have ha1 := mul_le_mul (ha i hi hc) hri hrn hl
    have ha2 : H.clock (s + 1) * ‖((sweepEndM sch ω d st0).site i).rExact‖ ^ 2 ≤
        H.lam ^ 2 * R ^ 2 :=
      mul_le_mul (clock_le_lam_sq H (s + 1)) (pow_le_pow_left₀ hrn hri 2) (by positivity)
        (by positivity)
    have ha3 : (R * H.lam) ^ 2 ≤ R * H.lam := by nlinarith [mul_nonneg hR0 hl, hB.hsmall]
    have ha4 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [ha4]; nlinarith
  · have hAeq : (sweepEndM sch ω d st0).siteA i - 1 =
        ((((sweepEndM sch ω d st0).site i).ℓ - 1 : ℝ) : ℂ) := by
      unfold GlobalStageState.siteA; rw [ite_eq_right hc]; push_cast; ring
    rw [hAeq, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨hn, ⟨hk0, p, hp⟩ | ⟨ξ, p, hp⟩⟩ := sweepEnd_site hV hT hC i hk
    · exact absurd (by rw [hp]; exact hk0) hc
    · have hℓ : ((sweepEndM sch ω d st0).site i).ℓ =
          (preconvertSite (H.clock s) (st0.site i)).ℓ := by rw [hp]; rfl
      rw [hℓ]
      by_cases hk0 : (st0.site i).kind = .coupled
      · exact (conv_ell_sub hB.hR hB.hsmall s _ hk0 (hB.stored i hk0) (hB.report i hk0)).trans hA
      · rw [preconvertSite_of_ne _ _ hk0]
        have h1 := h0 i (mem_active_of_ne hn)
        have h2 : st0.siteA i - 1 = (((st0.site i).ℓ - 1 : ℝ) : ℂ) := by
          unfold GlobalStageState.siteA; rw [ite_eq_right hk0]; push_cast; ring
        rwa [h2, Complex.norm_real, Real.norm_eq_abs] at h1

end A1

/-! ## 2. One energy -/

/-- **Input of the first reset at one energy**: supplied by the geometry (`ord`) and by the row sweep.
Nothing is said about the state after the reset. -/
structure SweepEndIn (P : ScaleParams) (H : HorizonConfig P) (I : Incl P) (π : Par) (Sc : InstallScales)
    (s : ℕ) (st0 sw : GlobalStageState H.L) (M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D ε : ℝ) where
  ord : OrdInstall H.L Sc (s + 1) st0.terminalSet sw.terminalSet
  core : PreResetCore (bufP (BfSplice P H I π s) (BfSplice_ord P H I π s) (s + 1))
    (bufH H (BfSplice_ord P H I π s) (s + 1)) s sw
  core_MG : core.M_G ≤ M_G
  Λ : ℝ
  C_ρ : ℝ
  Ds : ℝ
  Cs : ℝ
  lag : SweepLag H s sw Λ C_ρ Λ₀ C_ρ₀
  room : SweepRoom H s sw κ_sw ρ_sw C₁ Ds Cs
  hθ : core.θ₁ = 2 * resetCinv C₀ (H.clock (s + 1)) * (Λ * H.clock s ^ lagExp)
  hψ : core.ψ₁ = 2 * resetCinv C₀ (H.clock (s + 1)) * lagBPlus H s Λ C_ρ
  hMd : core.M_diag = C_D * core.θ₁
  /-- The sharp constant of the sweep end fits below the mid-stage level. -/
  hCs : (1 + ε) * Cs ≤ csMid P π (s + 1)

/-- Constant of the reset radius: `resetRad s = 1/(K log(2/t_{s+1}))`. -/
def stdRad {P : ScaleParams} (H : HorizonConfig P) (K : ℝ) (s : ℕ) : ℝ :=
  1 / (K * Real.log (2 / H.clock (s + 1)))

/-- **`BufB s → BufBMid (s + 1)` and the room clause, at one energy.** -/
theorem firstReset_point
    (c_r c_A M_G C_A M_aux C_r ρ C_met c_ell Λ₀ C_ρ₀ κ_sw κ_mid ρ_sw ρ_mid C₁ C₁' : ℝ)
    (hcr : 0 < c_r) (hcA : 0 < c_A) (hMG : 0 ≤ M_G) (hCA : 0 ≤ C_A) (hMa : 0 ≤ M_aux) (hCr : 0 ≤ C_r)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hcell : 0 < c_ell) (hΛ₀ : 0 ≤ Λ₀) (hCρ₀ : 0 ≤ C_ρ₀)
    (hκ0 : 0 ≤ κ_sw) (hκ : κ_sw < κ_mid) (hρm : ρ_sw < ρ_mid) (hC₁ : 0 ≤ C₁) (hC₁' : C₁ < C₁') :
    ∃ C₀ K C_b C_D : ℝ, 1 ≤ C₀ ∧ 0 < K ∧ 1 ≤ C_b ∧ 0 ≤ C_D ∧
      ∀ (P : ScaleParams) (H : HorizonConfig P), c_r ≤ P.c_r → c_A ≤ P.c_A → P.C_A ≤ C_A →
        P.M_aux ≤ M_aux → P.C_r ≤ C_r → P.ρ_shift ≤ ρ → P.C_met ≤ C_met → c_ell ≤ P.c_ell →
        κ_mid ≤ kappaMid P.q → ρ_mid ≤ rhoMid P →
        ∀ (I : Incl P) (π : Par) (Sc : InstallScales) (s : ℕ) (η : Torus3D H.L → Bool)
          (st0 sw : GlobalStageState H.L) (ε Kc : ℝ), s < H.m → BufB P H I π Sc s η st0 →
          AllRooms P H I π s ε → C_b * rootEps (H.clock (s + 1)) ≤ ε → ε ≤ 1 →
          0 ≤ Kc → CoreSmall P π Kc →
          ∀ (O : SweepOutcome P H (BfSplice P H I π s) η s st0), SweepOutcomeK O (Kc * H.lam) →
          sw.site = O.states O.n →
          (∀ i ∈ sw.activeSet, ‖sw.siteA i - 1‖ ≤ (BfSplice P H I π s).A1 s) →
          SweepEndIn P H I π Sc s st0 sw M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D ε →
          ∀ rS : {i // i ∈ sw.activeSet} → ℂ,
          (∀ i : {x // x ∈ sw.activeSet}, ‖rS i - ((sw.site i.1).rExact +
            firstResetZ (stdRad H K s) sw i)‖ ≤ (H.clock (s + 1)) ^ (5000 : ℕ)) →
          BufBMid P H I π Sc (s + 1) η
              (updateActiveR sw (fun i => (sw.site i.1).rExact + firstResetZ (stdRad H K s) sw i) rS) ∧
            midRoom P H π C₁' (s + 1) η
              (updateActiveR sw (fun i => (sw.site i.1).rExact + firstResetZ (stdRad H K s) sw i) rS) := by
  obtain ⟨C₀, K, C_b, C_D, hC₀, hK, hCb, hCD, Hc⟩ := first_reset_complete c_r c_A M_G C_A M_aux C_r ρ
    C_met c_ell Λ₀ C_ρ₀ 1 κ_sw κ_mid ρ_sw ρ_mid C₁ C₁' hcr hcA hMG hCA hMa hCr hρ0 hρ1 hcell hΛ₀ hCρ₀
    zero_le_one hκ0 hκ hρm hC₁ hC₁'
  refine ⟨C₀, K, C_b, C_D, hC₀, hK, hCb, hCD, ?_⟩
  intro P H g1 g2 g3 g4 g5 g6 g7 g9 hκm hρm' I π Sc s η st0 sw ε Kc hs hin hR hεb hε1 hKc hSm O hOK
    hsite hA1 J rS hstored
  let B := BfSplice P H I π s
  have hO : StageBuffersOrd B := BfSplice_ord P H I π s
  have hb : BufferedLegal P H B s η st0 := splice_input hin.1.buf
  let C := J.core
  have htc : sw.t = H.clock (s + 1) := C.ht_sw
  have ht0 : 0 ≤ sw.t := by rw [htc]; exact (H.clock_pos _).le
  have Loc := O.local_of_outcome hb sw hsite C.hstage_sw C.ht_sw
  have ha := O.a_buf_of_outcome hb sw hsite
  have hz : firstResetZ (stdRad H K s) sw =
      firstResetZ (P := bufP B hO (s + 1)) (H := bufH H hO (s + 1))
        (1 / (K * Real.log (2 / sw.t))) sw := by
    rw [htc]; rfl
  have hεt : C_b * rootEps sw.t ≤ ε := by rw [htc]; exact hεb
  have r1 := hR.splice.c_κ
  have r2 := hR.splice.C_κ
  have r3 := hR.splice.A1
  obtain ⟨An, hθ, hLA, hM⟩ := Hc (bufP B hO (s + 1)) (bufH H hO (s + 1)) s sw C
    (g1.trans (B.hc_r _)) (g2.trans (B.hc_A _)) ((B.hC_A _).trans g3) ((B.hM_aux _).trans g4)
    ((B.hC_r _).trans g5) g6 g7 J.core_MG g9 (fun i hi => (Loc.hell i hi).1) ha J.Λ J.C_ρ J.Ds J.Cs
    ⟨J.lag.Λ_nn, J.lag.Λ_le, J.lag.Cρ_nn, J.lag.Cρ_le, J.lag.sup, J.lag.bPlus⟩
    ⟨J.room.D_nn, J.room.Cs_nn, J.room.D_le, J.room.room⟩
    (by rw [htc]; exact J.hθ) (by rw [htc]; exact J.hψ) J.hMd (hεt.trans hε1) (B.c_κ s) (B.C_κ s)
    (kappa_bounds_of_outcomeK hOK hb sw hsite)
    (show B.c_κ (s + 1) ≤ B.c_κ s - C_b * rootEps sw.t by linarith)
    (show B.C_κ s + C_b * rootEps sw.t ≤ B.C_κ (s + 1) by linarith) rS
    (fun i => by rw [← hz, htc]; exact hstored i)
  rw [hz]
  rw [one_mul] at hθ
  have hleg := legal_reset_buffered B hO η hs st0 hb O sw hsite _ rS An fun i hi =>
    (add_le_add (hA1 i hi) (hLA.trans hεt)).trans r3
  refine ⟨⟨sweep_bufLegalMMid hs hin.1 J.ord (splice_output hleg), ?_⟩, ?_⟩
  · exact core_sweep I π (idx := Par.spliceIdx s) (hidx := Par.spliceIdx_mono s) O hOK hKc le_rfl hSm
      hb hin.2 sw hsite _ rS An.hz₁ (hθ.trans hεt) hR.splice
      ⟨by linarith [hR.core_sweep.1], by linarith [hR.core_sweep.2]⟩
  · have hpt : 0 ≤ sw.t ^ (1 + Freedman.deltaPar) := Real.rpow_nonneg ht0 _
    have hCs : (1 + C_b * rootEps sw.t) * J.Cs ≤ csMid P π (s + 1) :=
      (mul_le_mul_of_nonneg_right (by linarith) J.room.Cs_nn).trans J.hCs
    exact ⟨fun i => (hM.fourth i).trans (mul_le_mul_of_nonneg_right hκm hpt),
      Traces.opNormLe_mono hM.shifted hρm', hM.sharp.mono le_rfl hCs ht0⟩

/-! ## 3. The family statement for `ExecDataM` -/

/-- `Kc` of the sweep. -/
def sweepKc (P : ScaleParams) : ℝ := 3 * (P.C_r + 1) ^ 2

lemma sweepKc_nonneg (P : ScaleParams) : 0 ≤ sweepKc P := by unfold sweepKc; positivity

/-- The auxiliary cap of the spliced buffer is above `4 λ`. -/
lemma four_lam_le (H : HorizonConfig P) (I : Incl P) {π : Par} {Kc : ℝ} (hKc : 0 ≤ Kc)
    (hS : CoreSmall P π Kc) (s k : ℕ) : 4 * H.lam ≤ (BfSplice P H I π s).M_aux k := by
  have h1 : (1 : ℝ) ≤ P.C_r := (by unfold stage0MR; norm_num : (1 : ℝ) ≤ 2 * stage0MR).trans I.hCr
  have h2 := H.lam_le_two_sigma
  have hσ := P.hσ0
  have h3 : gapMin P ≤ P.M_aux := by
    unfold gapMin
    exact (min_le_right _ _).trans <| (min_le_right _ _).trans <| (min_le_right _ _).trans <|
      (min_le_right _ _).trans <| (min_le_right _ _).trans (min_le_left _ _)
  have h4 : π.τ ≤ (π.splice s).f k := π.frac_ge _
  have h5 : (BfSplice P H I π s).M_aux k = (π.splice s).f k * P.M_aux := by
    change lin 0 P.M_aux _ = _; unfold lin; ring
  unfold CoreSmall at hS
  have h0 : (2 : ℝ) ≤ 2 * P.C_r ^ 2 + Kc := by nlinarith
  have h6 : 2 * (2 * P.σ) ≤ (2 * P.C_r ^ 2 + Kc) * (2 * P.σ) :=
    mul_le_mul_of_nonneg_right h0 (by linarith)
  have h7 := mul_le_mul_of_nonneg_left h3 π.hτ0.le
  have h8 := mul_le_mul_of_nonneg_right h4 P.hMaux_pos.le
  rw [h5]; linarith

section Family

variable {PrivCoord : Type} {PrivVal : PrivCoord → Type}

/-- Smallness of the disorder used by the sweep (constants of `P` only). -/
structure SigmaSmall (P : ScaleParams) (H : HorizonConfig P) (π : Par) : Prop where
  sweep : SweepSmall P H
  A1 : 3 * ((P.C_r + 1) * H.lam) ≤ 1 / 1000
  core : CoreSmall P π (sweepKc P)

/-- **Hypotheses on one stage of the run**, at every energy off the new cuts. -/
structure StageIn (D : ExecDataM P H PrivCoord PrivVal) (ω : FullOmega H.L H.m PrivCoord PrivVal)
    (s : Fin H.m) (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ) (I : Incl P) (π : Par)
    (Sc : InstallScales) (M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D ε : ℝ) : Prop where
  /-- Trials of the run are committed (`trialsCommitted_of_sound`). -/
  committed : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
    TrialsCommitted (D.sched s) ω (D.dec ω s st_in E) (st_in E)
  /-- Decisions and stored vector are constant on cells. -/
  const : DataConst D ω s st_in prevCuts
  /-- Stored precision. -/
  stored : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
    ∀ i : {i // i ∈ (execSweepStateM D ω s st_in E).activeSet},
      ‖D.stored ω s st_in E i.1 - (((execSweepStateM D ω s st_in E).site i.1).rExact +
        execZM D ω s st_in E i)‖ ≤ (H.clock (s + 1)) ^ (5000 : ℕ)
  /-- Output of the row sweep and of the installation geometry. -/
  sweepEnd : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
    Nonempty (SweepEndIn P H I π Sc s (st_in E) (execSweepStateM D ω s st_in E) M_G Λ₀ C_ρ₀ κ_sw ρ_sw
      C₁ C₀ C_D ε)

/-- **`Buf s → BufMid (s + 1)` for the mass-aware execution.** -/
theorem execM_bufMid
    (c_r c_A M_G C_A M_aux C_r ρ C_met c_ell Λ₀ C_ρ₀ κ_sw κ_mid ρ_sw ρ_mid C₁ C₁' : ℝ)
    (hcr : 0 < c_r) (hcA : 0 < c_A) (hMG : 0 ≤ M_G) (hCA : 0 ≤ C_A) (hMa : 0 ≤ M_aux) (hCr : 0 ≤ C_r)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hcell : 0 < c_ell) (hΛ₀ : 0 ≤ Λ₀) (hCρ₀ : 0 ≤ C_ρ₀)
    (hκ0 : 0 ≤ κ_sw) (hκ : κ_sw < κ_mid) (hρm : ρ_sw < ρ_mid) (hC₁ : 0 ≤ C₁) (hC₁' : C₁ < C₁') :
    ∃ C₀ K C_b C_D : ℝ, 1 ≤ C₀ ∧ 0 < K ∧ 1 ≤ C_b ∧ 0 ≤ C_D ∧
      ∀ (P : ScaleParams) (H : HorizonConfig P), c_r ≤ P.c_r → c_A ≤ P.c_A → P.C_A ≤ C_A →
        P.M_aux ≤ M_aux → P.C_r ≤ C_r → P.ρ_shift ≤ ρ → P.C_met ≤ C_met → c_ell ≤ P.c_ell →
        κ_mid ≤ kappaMid P.q → ρ_mid ≤ rhoMid P →
        ∀ (I : Incl P) (π : Par) (C_ord c_o : ℝ) (PrivCoord : Type) (PrivVal : PrivCoord → Type)
          (Qx Qmx : FamPred H PrivCoord PrivVal) (D : ExecDataM P H PrivCoord PrivVal)
          (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
          (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ) (ε : ℝ),
          SigmaSmall P H π → AllRooms P H I π s ε → C_b * rootEps (H.clock (s + 1)) ≤ ε → ε ≤ 1 →
          P.C_ell * Real.sqrt (P.w * H.clock s) ≤ ε →
          SchedOK D ω s → D.resetRad s = stdRad H K s →
          StageIn D ω s st_in prevCuts I π (stdScales H C_ord c_o) M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D ε →
          bufC I π C_ord c_o (ExtraQ π Qx) s ω st_in prevCuts →
          Qmx (s + 1) ω (execNextM D ω s st_in) (execCutsM D ω s st_in prevCuts) →
          bufMidC I π C_ord c_o (ExtraQm π C₁' Qmx) (s + 1) ω (execNextM D ω s st_in)
            (execCutsM D ω s st_in prevCuts) := by
  obtain ⟨C₀, K, C_b, C_D, hC₀, hK, hCb, hCD, Hp⟩ := firstReset_point c_r c_A M_G C_A M_aux C_r ρ
    C_met c_ell Λ₀ C_ρ₀ κ_sw κ_mid ρ_sw ρ_mid C₁ C₁' hcr hcA hMG hCA hMa hCr hρ0 hρ1 hcell hΛ₀ hCρ₀
    hκ0 hκ hρm hC₁ hC₁'
  refine ⟨C₀, K, C_b, C_D, hC₀, hK, hCb, hCD, ?_⟩
  intro P H g1 g2 g3 g4 g5 g6 g7 g9 hκm hρm' I π C_ord c_o PrivCoord PrivVal Qx Qmx D ω s st_in prevCuts
    ε hS hR hεb hε1 hεd hO hrad J hin hQ
  have hF : FamRegular s.val ω st_in prevCuts := hin.1.2
  have hT : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
      SweepTruth (D.sched s) ω (st_in E) (planSign ω s) (planSign ω (s + 1)) (fullOmegaTrueSign ω) :=
    fun E hE hn => sweepTruth_of_entry (D.sched s) ω hS.sweep
      (hin.1.1 E hE (mem_execCuts_of_prev hn)).1.buf hO.rule hO.seed
      (hF.sign_cons E hE (mem_execCuts_of_prev hn)) (hin.2.aux E hE (mem_execCuts_of_prev hn))
  have key : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
      BufBMid P H I π (stdScales H C_ord c_o) (s + 1) (fullOmegaTrueSign ω) (execNextM D ω s st_in E) ∧
        midRoom P H π C₁' (s + 1) (fullOmegaTrueSign ω) (execNextM D ω s st_in E) := by
    intro E hE hn
    have hn' := mem_execCuts_of_prev hn
    have hbB := hin.1.1 E hE hn'
    have hb : BufferedLegal P H (BfSplice P H I π s) s (fullOmegaTrueSign ω) (st_in E) :=
      splice_input hbB.1.buf
    obtain ⟨J'⟩ := J.sweepEnd E hE hn
    have hCom := J.committed E hE hn
    obtain ⟨O, hOK, hsite⟩ := sweep_outcome_of_entry (D.sched s) ω (D.dec ω s st_in E) hS.sweep
      hO.valid hCom hb hO.rule hO.seed (hF.sign_cons E hE hn') (hin.2.aux E hE hn')
      (four_lam_le H I (sweepKc_nonneg P) hS.core s (s + 1))
      (hεd.trans (by linarith [hR.splice.M_aux]))
    obtain ⟨hr, -, ha⟩ := sweep_r_and_core I π (idx := Par.spliceIdx s) (hidx := Par.spliceIdx_mono s) O
      hOK (sweepKc_nonneg P) le_rfl hS.core hb hbB.2 (execSweepStateM D ω s st_in E) hsite
    have hCr0 : 0 ≤ (BfSplice P H I π s).C_r s :=
      (by unfold stage0MR; norm_num : (0 : ℝ) ≤ 2 * stage0MR).trans
        (Buf0.le_lin_up I.hCr ((π.splice s).pos s).le)
    have hA1 := sweepEnd_A1 hO.valid (hT E hE hn) hCom (entryBox_of_buffered hS.sweep hb)
      (((BfSplice P H I π s).hC_r s).trans (by linarith)) hCr0
      (hS.A1.trans (Buf0.le_lin_up (by norm_num) ((π.splice s).pos s).le :
        (1 / 1000 : ℝ) ≤ (BfSplice P H I π s).A1 s))
      (fun i hi => (hb.A_buf i hi).2.2) (fun i hi => (hr i hi).2.2) ha
    have hz : execZM D ω s st_in E = firstResetZ (stdRad H K s) (execSweepStateM D ω s st_in E) := by
      unfold execZM; rw [hrad]
    have h := Hp P H g1 g2 g3 g4 g5 g6 g7 g9 hκm hρm' I π (stdScales H C_ord c_o) s
      (fullOmegaTrueSign ω) (st_in E) (execSweepStateM D ω s st_in E) ε (sweepKc P) s.isLt hbB hR hεb hε1
      (sweepKc_nonneg P) hS.core O hOK hsite hA1 J' (fun i => D.stored ω s st_in E i.1)
      (fun i => by rw [← hz]; exact J.stored E hE hn i)
    rw [← hz] at h
    exact h
  exact ⟨⟨fun E hE hn => (key E hE hn).1, famRegular_execNextM hO J.const hF hT J.committed J.stored⟩,
    ⟨fun E hE hn => (key E hE hn).2, famAuxPending_execNextM hO hin.2.aux, hQ⟩⟩

end Family

end

end Anderson3D.GapA.Exec
