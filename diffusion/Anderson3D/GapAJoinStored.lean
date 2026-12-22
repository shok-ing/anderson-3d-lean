import Anderson3D.GapAJoinBand
import Anderson3D.GapAExec2StoredRun
import Anderson3D.GapALegalRowInput
import Anderson3D.GapASchedRun

/-!
# The first-reset input along the stored run of the concrete schedule

* `joinIn_sched`: for `sched F A_pass signOf s` the installation geometry and the disjointness of the
  tested regions follow from the soundness of the decisions and two clock conditions.
* `stored_storedIn`: `StoredIn` at the band parameters, from the soundness of the decisions, the retry
  bound, the stored precision, the row exports and the form exports.
-/

namespace Anderson3D.GapAJoin

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapALegalForm Anderson3D.Buf0 Anderson3D.GapAReset2
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapCLegal Anderson3D.FullAssemblyRepaired3
open Anderson3D.Stage0Discharge Anderson3D.GapCForm Anderson3D.GapC.Geo Anderson3D.GapCGlue
open Anderson3D.GapLoc Anderson3D.Multiscale
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular)
open AndersonTools

noncomputable section

section Sched

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
  {I : SchedInp P H} {F : SeedFam P_priv I privSite} {A_pass : ℝ}

/-- **`JoinIn` for the concrete schedule** from the row and form exports. -/
theorem joinIn_sched {signOf : GlobalStageState H.L → Torus3D H.L → Bool} {s : Fin H.m}
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {d : ∀ k, TileDecision (sched F A_pass signOf s) k}
    {st0 : GlobalStageState H.L} {C_ρ₀ Chi e : ℝ}
    (hS : SoundPrefixes (sched F A_pass signOf s) ω d st0) (ht : H.clock s ≤ schedTstar I.B)
    (hsw : H.clock 0 ≤ swClock I.B 4096)
    (hrows : ∃ (K : RowConst) (R : RunConst) (Rd : ℕ) (H_in C_in : ℝ),
      RunInputs (sched F A_pass signOf s) ω d st0 K R 4096 Rd H_in C_in ∧ RowTails K R Rd ∧
        K.C_ρ ≤ C_ρ₀)
    (hforms : ∃ c : SiteConst, SiteFit P H s c e ∧
      EnergyRecords P st0 (sweepN (sched F A_pass signOf s) d)
        (sweepSeq (sched F A_pass signOf s) ω d st0) Chi ((P.c_r / P.C_A) ^ 2) e ∧
      KernelRecords P st0 (sweepN (sched F A_pass signOf s) d)
        (sweepSeq (sched F A_pass signOf s) ω d st0) (c.ηc (H.clock s)))
    (hpole : st0.E ∉ termPoles (sweepEndM (sched F A_pass signOf s) ω d st0)) :
    JoinIn (sched F A_pass signOf s) ω d st0 (stdScales H (swCord I.B 4096) (swSep P.q)) C_ρ₀ Chi e where
  ord := by
    refine ordInstall_sweepEndM _ ω d st0 (sched_valid F A_pass signOf s).order_nodup
      (fun j hj ha => alarmSound_of_sound _ ω d st0 hS j hj ha) (B := I.B) (N := 4096) (fun _ => le_rfl) ?_ hsw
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
  rows := hrows
  forms := hforms
  tests := sched_runDisjoint F A_pass signOf s d ht
  pole := hpole

/-- **`StoredIn` at the band parameters.** `Cx` and `t₀` are chosen before `σ` and the horizon. What is
left at every energy off the new cuts: soundness of the decisions, the retry bound, the stored
precision, the row exports and the form exports. -/
theorem band_storedIn {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q)
    (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc) (C_e C₀ C_D : ℝ) (hCe : 0 ≤ C_e) (hC₀ : 1 ≤ C₀)
    (hCD : 0 ≤ C_D) (B₀ : ℕ) :
    ∃ Cx t₀ : ℝ, 5 ≤ Cx ∧ 0 < t₀ ∧ ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b),
      let P := mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt
      ∀ (H : HorizonConfig P), H.clock 0 ≤ t₀ →
        ∀ (Ic : Incl P) (π : Par) (α Cθ : ℝ) (PrivCoord : Type) [Fintype PrivCoord]
          [DecidableEq PrivCoord] (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)]
          [∀ c, DecidableEq (PrivVal c)] (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
          (privSite : PrivCoord → Torus3D H.L) (I : SchedInp P H) (F : SeedFam P_priv I privSite)
          (A_pass : ℝ) (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (K : ℝ)
          (Qf : FamPred H PrivCoord PrivVal) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
          (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ),
          I.B = B₀ → α ≤ Freedman.aStarPar / 2 → Cx ≤ Cθ → 8 ≤ Cθ * Real.sqrt q →
          SigmaSmall P H π → AllRooms P H Ic π s (budget3 H α Cθ s) →
          InstallNumerics P H (stdScales H (swCord I.B 4096) (swSep P.q)) →
          RunLocOK RL P.u P.v →
          bufC Ic π (swCord I.B 4096) (swSep P.q) (ExtraQ π (recAnd RL Qf)) s ω st_in prevCuts →
          let D := storedExec RL (stdRad H K ·.val)
          let sc := sched F A_pass stageSign s
          (∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
            SoundPrefixes sc ω (D.dec ω s st_in E) (st_in E)) →
          (∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
            ∀ j (hj : j < sc.order.length), (D.dec ω s st_in E sc.order[j]).accept = false →
              (OrdinaryTile.tileP (sc.retryCfg sc.order[j])).eventProb
                (trialFailM (sc.retryCfg sc.order[j])
                  (rollbackM sc (prefixAccM sc ω (D.dec ω s st_in E) (st_in E) j) sc.order[j])
                  (prefixAccM sc ω (D.dec ω s st_in E) (st_in E) j).mass
                  (sc.signOf (rollbackM sc (prefixAccM sc ω (D.dec ω s st_in E) (st_in E) j)
                    sc.order[j])) sc.A_pass) < 1) →
          (∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
            ∀ i : {i // i ∈ (execSweepStateM D ω s st_in E).activeSet},
              ‖D.stored ω s st_in E i.1 - (((execSweepStateM D ω s st_in E).site i.1).rExact +
                execZM D ω s st_in E i)‖ ≤ (H.clock (s + 1)) ^ (5000 : ℕ)) →
          (∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
            ∃ (K : RowConst) (R : RunConst) (Rd : ℕ) (H_in C_in : ℝ),
              RunInputs sc ω (D.dec ω s st_in E) (st_in E) K R 4096 Rd H_in C_in ∧ RowTails K R Rd ∧
                K.C_ρ ≤ P.C_r + P.C_r / P.c_A) →
          (∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
            ∃ c : SiteConst, SiteFit P H s c (C_e * formClk (H.clock s)) ∧
              EnergyRecords P (st_in E) (sweepN sc (D.dec ω s st_in E))
                (sweepSeq sc ω (D.dec ω s st_in E) (st_in E)) ((BfSplice P H Ic π s).C_broad s)
                ((P.c_r / P.C_A) ^ 2) (C_e * formClk (H.clock s)) ∧
              KernelRecords P (st_in E) (sweepN sc (D.dec ω s st_in E))
                (sweepSeq sc ω (D.dec ω s st_in E) (st_in E)) (c.ηc (H.clock s))) →
          StoredIn RL K ω s st_in prevCuts Ic π (stdScales H (swCord I.B 4096) (swSep P.q))
            (coreMG joinΛ P.c_A P.C_r) joinΛ (P.C_r + P.C_r / P.c_A) (kappaSw q)
            (rhoMid P - capGain P.w P.ρ_shift / 4) (10 * C_e) C₀ C_D (budget3 H α Cθ s) := by
  obtain ⟨Cx, t₁, hCx, ht₁, Hc⟩ := band_sweepEnd ha hab hb q hq_lo hq_lt1 Nc hNc C_e C₀ C_D hCe hC₀ hCD
  refine ⟨Cx, min t₁ (min (schedTstar B₀) (swClock B₀ 4096)), hCx,
    lt_min ht₁ (lt_min (schedTstar_pos B₀) (swClock_pos B₀ 4096)), ?_⟩
  intro σ hσ0 hσ_lt P H hcl Ic π α Cθ PrivCoord _ _ PrivVal _ _ P_priv privSite I F A_pass RL K Qf ω s
    st_in prevCuts hIB hα hCθ h8 hS hR hNum hD hin D sc hsound hretry hstored hrows hforms
  subst hIB
  refine ⟨hsound, hretry, hstored, ?_⟩
  have hF : FamRegular s.val ω st_in prevCuts := hin.1.2
  refine Hc σ hσ0 hσ_lt H (hcl.trans (min_le_left _ _)) Ic π (swCord I.B 4096) (swSep P.q) α Cθ PrivCoord
    PrivVal (recAnd RL Qf) D ω s st_in prevCuts hα hCθ h8 hS hR hNum (schedOK_stored ω s) hin
    (fun E hE hn => committed_of_sound (schedOK_stored ω s) (hsound E hE hn) (hretry E hE hn))
    fun E hE hn => ?_
  refine joinIn_sched (hsound E hE hn)
    (((GapC.clock_le_zero H s).trans hcl).trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hcl.trans ((min_le_right _ _).trans (min_le_right _ _))) (hrows E hE hn) (hforms E hE hn) ?_
  rw [hF.energy E hE (mem_execCuts_of_prev hn)]
  exact termPoles_storedExec hD hin.2.rest.1 hE hn

end Sched

end

end Anderson3D.GapAJoin
