import Anderson3D.GapAExec2Conc

/-!
# Precision of the stored first reset, part 2: the stage map

`stageMap_of_inputs` with a weaker clause on the stored vector of the first reset.  The precision
`t^5000` of the stored vector is proved from the legality of the state at the exact root and from the size
of the displacement of the reset; both come out of the reset theorem for its own constants, so they must
be available where the stored vector is compared.

* `RootAt` : the state at the exact root satisfies `BufBMid`, and the displacement is at most `ε`.
* `StageInS` : `StageIn` with `stored` under the hypothesis `RootAt` (`StageIn.toS`).
* `firstReset_point_start`, `execM_bufMid_start`, `stageMap_of_inputs_start` : the three theorems of
  `GapAExec2Run`, `GapAExec2Conc` with this input.
-/

namespace Anderson3D.GapLoc

open Anderson3D.GapA.Exec
open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset
open Anderson3D.GapALegal Anderson3D.Buf0 Anderson3D.Multiscale Anderson3D.GapAReset2
open Anderson3D.GapCLegal Anderson3D.FullAssemblyRepaired3 Anderson3D.Stage0Discharge
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular FamAuxPending)
open AndersonTools

open Anderson3D.GapA.Sched Anderson3D.GapCGlue Anderson3D.GapLoc
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular FamAuxPending FamCommit swOfF inputsOfF famRun)
noncomputable section

/-! ## 1. One energy -/

/-- **`firstReset_point` with the size of the displacement.** -/
theorem firstReset_point_start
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
          (∀ rS : {i // i ∈ sw.activeSet} → ℂ,
            (∀ i : {x // x ∈ sw.activeSet}, ‖rS i - ((sw.site i.1).rExact +
              firstResetZ (stdRad H K s) sw i)‖ ≤ (H.clock (s + 1)) ^ (5000 : ℕ)) →
            BufBMid P H I π Sc (s + 1) η
                (updateActiveR sw (fun i => (sw.site i.1).rExact + firstResetZ (stdRad H K s) sw i) rS) ∧
              midRoom P H π C₁' (s + 1) η
                (updateActiveR sw (fun i => (sw.site i.1).rExact + firstResetZ (stdRad H K s) sw i) rS)) ∧
          ∀ i, ‖firstResetZ (stdRad H K s) sw i‖ ≤ ε := by
  obtain ⟨C₀, K, C_b, C_D, hC₀, hK, hCb, hCD, Hc⟩ := first_reset_complete c_r c_A M_G C_A M_aux C_r ρ
    C_met c_ell Λ₀ C_ρ₀ 1 κ_sw κ_mid ρ_sw ρ_mid C₁ C₁' hcr hcA hMG hCA hMa hCr hρ0 hρ1 hcell hΛ₀ hCρ₀
    zero_le_one hκ0 hκ hρm hC₁ hC₁'
  refine ⟨C₀, K, C_b, C_D, hC₀, hK, hCb, hCD, ?_⟩
  intro P H g1 g2 g3 g4 g5 g6 g7 g9 hκm hρm' I π Sc s η st0 sw ε Kc hs hin hR hεb hε1 hKc hSm O hOK
    hsite hA1 J
  suffices key : ∀ rS : {i // i ∈ sw.activeSet} → ℂ,
      (∀ i : {x // x ∈ sw.activeSet}, ‖rS i - ((sw.site i.1).rExact +
        firstResetZ (stdRad H K s) sw i)‖ ≤ (H.clock (s + 1)) ^ (5000 : ℕ)) →
      (BufBMid P H I π Sc (s + 1) η
          (updateActiveR sw (fun i => (sw.site i.1).rExact + firstResetZ (stdRad H K s) sw i) rS) ∧
        midRoom P H π C₁' (s + 1) η
          (updateActiveR sw (fun i => (sw.site i.1).rExact + firstResetZ (stdRad H K s) sw i) rS)) ∧
      ∀ i, ‖firstResetZ (stdRad H K s) sw i‖ ≤ ε from
    ⟨fun rS h => (key rS h).1, (key (fun i => (sw.site i.1).rExact + firstResetZ (stdRad H K s) sw i)
      fun i => by rw [sub_self, norm_zero]; exact pow_nonneg (H.clock_pos _).le _).2⟩
  intro rS hstored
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
  refine ⟨⟨⟨sweep_bufLegalMMid hs hin.1 J.ord (splice_output hleg), ?_⟩, ?_⟩,
    fun i => (norm_le_pi_norm _ i).trans (An.hz₁.trans (hθ.trans hεt))⟩
  · exact core_sweep I π (idx := Par.spliceIdx s) (hidx := Par.spliceIdx_mono s) O hOK hKc le_rfl hSm
      hb hin.2 sw hsite _ rS An.hz₁ (hθ.trans hεt) hR.splice
      ⟨by linarith [hR.core_sweep.1], by linarith [hR.core_sweep.2]⟩
  · have hpt : 0 ≤ sw.t ^ (1 + Freedman.deltaPar) := Real.rpow_nonneg ht0 _
    have hCs : (1 + C_b * rootEps sw.t) * J.Cs ≤ csMid P π (s + 1) :=
      (mul_le_mul_of_nonneg_right (by linarith) J.room.Cs_nn).trans J.hCs
    exact ⟨fun i => (hM.fourth i).trans (mul_le_mul_of_nonneg_right hκm hpt),
      Traces.opNormLe_mono hM.shifted hρm', hM.sharp.mono le_rfl hCs ht0⟩

/-! ## 2. One stage -/

section Family

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} {PrivVal : PrivCoord → Type}

/-- **The state at the exact root of the first reset is admissible**, and the displacement of the reset
is within the budget `ε`. -/
structure RootAt (P : ScaleParams) (H : HorizonConfig P) (I : Incl P) (π : Par) (Sc : InstallScales)
    (s : ℕ) (η : Torus3D H.L → Bool) (ε : ℝ) (sw : GlobalStageState H.L)
    (z : {i // i ∈ sw.activeSet} → ℂ) : Prop where
  buf : BufBMid P H I π Sc (s + 1) η
    (updateActiveR sw (fun i => (sw.site i.1).rExact + z i) (fun i => (sw.site i.1).rExact + z i))
  small : ∀ i, ‖z i‖ ≤ ε

/-- **Hypotheses on one stage of the run**, at every energy off the new cuts, as
`StageIn`; the precision of the stored vector may use `RootAt`. -/
structure StageInS (D : ExecDataM P H PrivCoord PrivVal) (ω : FullOmega H.L H.m PrivCoord PrivVal)
    (s : Fin H.m) (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ) (I : Incl P) (π : Par)
    (Sc : InstallScales) (M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D ε : ℝ) : Prop where
  /-- Trials of the run are committed (`trialsCommitted_of_sound`). -/
  committed : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
    TrialsCommitted (D.sched s) ω (D.dec ω s st_in E) (st_in E)
  /-- Decisions and stored vector are constant on cells. -/
  const : DataConst D ω s st_in prevCuts
  /-- Stored precision. -/
  stored : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
    RootAt P H I π Sc s (fullOmegaTrueSign ω) ε (execSweepStateM D ω s st_in E) (execZM D ω s st_in E) →
    ∀ i : {i // i ∈ (execSweepStateM D ω s st_in E).activeSet},
      ‖D.stored ω s st_in E i.1 - (((execSweepStateM D ω s st_in E).site i.1).rExact +
        execZM D ω s st_in E i)‖ ≤ (H.clock (s + 1)) ^ (5000 : ℕ)
  /-- Output of the row sweep and of the installation geometry. -/
  sweepEnd : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
    Nonempty (SweepEndIn P H I π Sc s (st_in E) (execSweepStateM D ω s st_in E) M_G Λ₀ C_ρ₀ κ_sw ρ_sw
      C₁ C₀ C_D ε)

theorem StageIn.toS {D : ExecDataM P H PrivCoord PrivVal} {ω : FullOmega H.L H.m PrivCoord PrivVal}
    {s : Fin H.m} {st_in : ℝ → GlobalStageState H.L} {prevCuts : Finset ℝ} {I : Incl P} {π : Par}
    {Sc : InstallScales} {M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D ε : ℝ}
    (h : StageIn D ω s st_in prevCuts I π Sc M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D ε) :
    StageInS D ω s st_in prevCuts I π Sc M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D ε :=
  ⟨h.committed, h.const, fun E hE hn _ => h.stored E hE hn, h.sweepEnd⟩

/-- **`Buf s → BufMid (s + 1)` for the mass-aware execution.** -/
theorem execM_bufMid_start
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
          StageInS D ω s st_in prevCuts I π (stdScales H C_ord c_o) M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D ε →
          bufC I π C_ord c_o (ExtraQ π Qx) s ω st_in prevCuts →
          Qmx (s + 1) ω (execNextM D ω s st_in) (execCutsM D ω s st_in prevCuts) →
          bufMidC I π C_ord c_o (ExtraQm π C₁' Qmx) (s + 1) ω (execNextM D ω s st_in)
            (execCutsM D ω s st_in prevCuts) := by
  obtain ⟨C₀, K, C_b, C_D, hC₀, hK, hCb, hCD, Hp⟩ := firstReset_point_start c_r c_A M_G C_A M_aux C_r ρ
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
      (∀ i : {i // i ∈ (execSweepStateM D ω s st_in E).activeSet},
        ‖D.stored ω s st_in E i.1 - (((execSweepStateM D ω s st_in E).site i.1).rExact +
          execZM D ω s st_in E i)‖ ≤ (H.clock (s + 1)) ^ (5000 : ℕ)) ∧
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
    obtain ⟨h, hzε⟩ := Hp P H g1 g2 g3 g4 g5 g6 g7 g9 hκm hρm' I π (stdScales H C_ord c_o) s
      (fullOmegaTrueSign ω) (st_in E) (execSweepStateM D ω s st_in E) ε (sweepKc P) s.isLt hbB hR hεb hε1
      (sweepKc_nonneg P) hS.core O hOK hsite hA1 J'
    rw [← hz] at h hzε
    have hst := J.stored E hE hn ⟨(h _ fun i => by
      rw [sub_self, norm_zero]; exact pow_nonneg (H.clock_pos _).le _).1, hzε⟩
    exact ⟨hst, h (fun i => D.stored ω s st_in E i.1) hst⟩
  exact ⟨⟨fun E hE hn => (key E hE hn).2.1, famRegular_execNextM hO J.const hF hT J.committed
      fun E hE hn => (key E hE hn).1⟩,
    ⟨fun E hE hn => (key E hE hn).2.2, famAuxPending_execNextM hO hin.2.aux, hQ⟩⟩

end Family

/-! ## 3. The stage map -/

/-- **`stageMap_of_inputs` with the input `StageInS`.** -/
theorem stageMap_of_inputs_start
    (c_r c_A M_G C_A M_aux C_r ρ C_met c_ell Λ₀ C_ρ₀ κ_sw κ_mid ρ_sw ρ_mid C₁ C₁' : ℝ)
    (hcr : 0 < c_r) (hcA : 0 < c_A) (hMG : 0 ≤ M_G) (hCA : 0 ≤ C_A) (hMa : 0 ≤ M_aux) (hCr : 0 ≤ C_r)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hcell : 0 < c_ell) (hΛ₀ : 0 ≤ Λ₀) (hCρ₀ : 0 ≤ C_ρ₀)
    (hκ0 : 0 ≤ κ_sw) (hκ : κ_sw < κ_mid) (hρm : ρ_sw < ρ_mid) (hC₁ : 0 ≤ C₁) (hC₁' : C₁ < C₁') :
    ∃ C₀ K C_b C_D : ℝ, 1 ≤ C₀ ∧ 0 < K ∧ 1 ≤ C_b ∧ 0 ≤ C_D ∧
      ∀ (P : ScaleParams) (H : HorizonConfig P), c_r ≤ P.c_r → c_A ≤ P.c_A → P.C_A ≤ C_A →
        P.M_aux ≤ M_aux → P.C_r ≤ C_r → P.ρ_shift ≤ ρ → P.C_met ≤ C_met → c_ell ≤ P.c_ell →
        κ_mid ≤ kappaMid P.q → ρ_mid ≤ rhoMid P →
        ∀ (I : Incl P) (π : Par) (C_ord c_o α Cθ : ℝ) (PrivCoord : Type) (PrivVal : PrivCoord → Type)
          (Qx Qmx : FamPred H PrivCoord PrivVal) (D : ExecDataM P H PrivCoord PrivVal),
          SigmaSmall P H π → (∀ s, AllRooms P H I π s (budget3 H α Cθ s)) → α ≤ rootExp →
          α ≤ 1 / 2 → C_b ≤ Cθ → 0 ≤ P.C_ell → 2 * P.C_ell ≤ Cθ * Real.sqrt P.q →
          (∀ ω s, SchedOK D ω s) → (∀ s : Fin H.m, D.resetRad s = stdRad H K s) →
          (∀ ω (s : Fin H.m) st_in prevCuts, bufC I π C_ord c_o (ExtraQ π Qx) s ω st_in prevCuts →
            StageInS D ω s st_in prevCuts I π (stdScales H C_ord c_o) M_G Λ₀ C_ρ₀ κ_sw ρ_sw C₁ C₀ C_D
              (budget3 H α Cθ s) ∧
            Qmx (s + 1) ω (execNextM D ω s st_in) (execCutsM D ω s st_in prevCuts)) →
          StageMap I π C_ord c_o C₁' Qx Qmx D := by
  obtain ⟨C₀, K, C_b, C_D, hC₀, hK, hCb, hCD, Hm⟩ := execM_bufMid_start c_r c_A M_G C_A M_aux C_r ρ
    C_met c_ell Λ₀ C_ρ₀ κ_sw κ_mid ρ_sw ρ_mid C₁ C₁' hcr hcA hMG hCA hMa hCr hρ0 hρ1 hcell hΛ₀ hCρ₀
    hκ0 hκ hρm hC₁ hC₁'
  refine ⟨C₀, K, C_b, C_D, hC₀, hK, hCb, hCD, ?_⟩
  intro P H g1 g2 g3 g4 g5 g6 g7 g9 hκm hρm' I π C_ord c_o α Cθ PrivCoord PrivVal Qx Qmx D hS hR hα hα2
    hCbθ hCe0 hCe hO hrad hin ω s st_in prevCuts hb
  obtain ⟨b1, b2, b3⟩ := budget_ok H hα hα2 (zero_le_one.trans hCb) hCbθ hCe hCe0 (hR s)
  obtain ⟨J, hQ⟩ := hin ω s st_in prevCuts hb
  exact Hm P H g1 g2 g3 g4 g5 g6 g7 g9 hκm hρm' I π C_ord c_o PrivCoord PrivVal Qx Qmx D ω s st_in
    prevCuts _ hS (hR s) b1 b2 b3 (hO ω s) (hrad s) J hb hQ

end

end Anderson3D.GapLoc
