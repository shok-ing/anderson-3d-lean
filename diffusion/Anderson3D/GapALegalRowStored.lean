import Anderson3D.GapALegalRowJoin
import Anderson3D.GapAJoinStored

/-!
# Part A, O3: the row exports along the stored run

* `metricSweep_sound`: the metric data of a sweep of the concrete schedule, from sound decisions, the
  installation numerics, two clock conditions and the cover of the entering state.
* `exists_rows_stored`: at every energy off the new cuts, the row constants with `RunInputs` and
  `RowTails` exist for the decisions of `storedExec RL`. This is the row hypothesis of
  `GapAJoin.band_storedIn`. The inputs are the entering family predicate `bufC`, the soundness of the
  decisions, the retry bound, and numeric conditions; the clock is chosen before the horizon. The
  soundness and the retry bound are stated for `sweepDec`, as in `SoundFor` and `RetryFor`.
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.Multiscale Anderson3D.GapAJoin
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK
open Anderson3D.Buf0 Anderson3D.Stage0Discharge Anderson3D.GapCLegal Anderson3D.GapC.Geo
open Anderson3D.GapCGlue Anderson3D.GapLoc Anderson3D.FullAssemblyRepaired3
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular)
open AndersonTools

noncomputable section

section Concrete

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}

/-- **The metric data of one sweep** of the concrete schedule. -/
theorem metricSweep_sound (F : SeedFam P_priv I pSite) (A_pass : ℝ)
    (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (d : ∀ k, TileDecision (sched F A_pass signOf s) k)
    (st0 : GlobalStageState H.L) (hS : SoundPrefixes (sched F A_pass signOf s) ω d st0)
    (hnum : InstallNumerics P H (stdScales H (swCord I.B 4096) (swSep P.q)))
    (ht : H.clock s ≤ schedTstar I.B) (hsw : H.clock 0 ≤ swClock I.B 4096)
    (hcov : InstallCover H.L (stdScales H (swCord I.B 4096) (swSep P.q)) (outIndex H s)
      st0.terminalSet) :
    MetricSweep (sched F A_pass signOf s) ω d st0 I.B 4096 where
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
  alarm := fun j hj ha => alarmSound_of_sound _ ω d st0 hS j hj ha
  cover := hcov

end Concrete

/-- **The row exports along the stored run**, below one clock chosen before the horizon. -/
theorem exists_rows_stored (P₀ : ScaleParams) (B₀ : ℕ) (A_pass : ℝ) (hA : 1 ≤ A_pass)
    (hCsp₀ : 0 ≤ P₀.C_sp) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ (P : ScaleParams) (H : HorizonConfig P),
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
        I.B = B₀ → H.clock s ≤ t₀ → CoordSmall P H η → SweepRoomSmall P H (P.C_r + 1) Rv →
        (∀ k aux, TileSmall (I.cfg s k aux) A_pass (P.C_A + 3) ∧ ConvSmall (I.cfg s k aux) Rv η ∧
          ConvSmall (I.cfg s k aux) Rv (2 * η)) →
        4 * η ≤ (1 - π.τ) / 2 * gapMin P → SweepSmall P H →
        InstallNumerics P H (stdScales H (swCord I.B 4096) (swSep P.q)) →
        H.clock 0 ≤ swClock I.B 4096 →
        bufC Ic π (swCord I.B 4096) (swSep P.q) (ExtraQ π Qx) s ω st_in prevCuts →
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
          ∃ (K : RowConst) (R : RunConst) (Rd : ℕ) (H_in C_in : ℝ),
            RunInputs sc ω (D.dec ω s st_in E) (st_in E) K R 4096 Rd H_in C_in ∧ RowTails K R Rd ∧
              K.C_ρ ≤ P.C_r + P.C_r / P.c_A := by
  obtain ⟨t₁, h0, h1, h⟩ := exists_rows_sched P₀ B₀ A_pass hA hCsp₀
  refine ⟨min t₁ (schedTstar B₀), lt_min h0 (schedTstar_pos B₀), (min_le_left _ _).trans h1, ?_⟩
  intro P H e1 e2 e3 e4 e5 e6 hAg hAw hlam hhalf Ic π PrivCoord _ _ PrivVal _ _ P_priv I pSite F RL K Qx
    ω s st_in prevCuts Rv η hIB hs hcs hrm hsm hη hsw hnum hsc hin D sc dd hsound hretry E hE hn
  have hn' := mem_execCuts_of_prev hn
  have hO := schedOK_stored (RL := RL) (K := K) ω s
  have hB := (hin.1.1 E hE hn').1
  have hS : SoundPrefixes sc ω (D.dec ω s st_in E) (st_in E) := hsound E hE hn
  have ht : H.clock s ≤ schedTstar I.B := by rw [hIB]; exact hs.trans (min_le_right _ _)
  exact (h P H e1 e2 e3 e4 e5 e6 hAg hAw hlam hhalf PrivCoord PrivVal P_priv I pSite F stageSign s ω
    (D.dec ω s st_in E) (st_in E) (Bf P H Ic π) Rv η I.B 4096 _ _ _ _ hIB (hs.trans (min_le_left _ _))
    hcs hrm hsm hB.buf (coordMargin_Bf Ic π s hη) (hin.1.2.clock_eq E hE hn')
    (sweepTruth_of_entry sc ω hsw hB.buf hO.rule hO.seed (hin.1.2.sign_cons E hE hn')
      (hin.2.aux E hE hn'))
    (committed_of_sound hO hS (hretry E hE hn)) hS
    (metricSweep_sound F A_pass stageSign s ω (D.dec ω s st_in E) (st_in E) hS hnum ht hsc hB.met)).1

end

end Anderson3D.GapALegal
