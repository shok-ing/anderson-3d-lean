import Anderson3D.AugRunCaps

/-!
# (R2) along the stored run

* `term_first`, `term_retry`: the terminals at any prefix of a committed trial are terminal after the sweep.
* `preCaps_sched`: `PreCaps` at every prefix of a finished trial of the schedule.
* `committedCaps_of_inputs`: `CommittedCaps` for one sweep, from the inputs of the row sweep.
* `exists_committedCaps_stored`: the same along the stored run, below one clock, with the explicit constant `runC`.
* **`exists_finR2`**: for every `q` and `Cin` there is one clock `t₀` such that `FinR2 k` holds for all constants `k`
  with these `q`, `Cin`, with `k.R₀ = CrB + 1`, `k.η = etaB a b`, whose clock threshold is at most `t₀`.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.Multiscale Anderson3D.GapAJoin Anderson3D.GapBIn
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK PreFacts StageIn
open Anderson3D.OrdinaryTile.GapARetry Anderson3D.GapALegal Anderson3D.GapALegalForm
open Anderson3D.Buf0 Anderson3D.Stage0Discharge Anderson3D.GapCLegal Anderson3D.GapC.Geo
open Anderson3D.GapCGlue Anderson3D.GapLoc Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open Anderson3D.Multiscale.MasterRepair3 (FamPred)
open AndersonTools TrialUpdates

noncomputable section

section Generic

variable {P : ScaleParams} {H : HorizonConfig P} {s : ℕ} {Ω : Type} {sch : SweepSchedule P H Ω s}
  {ω : Ω} {d : ∀ k, TileDecision sch k} {st0 : GlobalStageState H.L}

lemma sweepRun_act_sub (j : ℕ) (hj : j < sch.order.length) :
    (sweepRunM sch ω d st0).st.activeSet ⊆
      (accM sch (tileStepM sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j]))).act := by
  have h1 := runM_act_anti (ω := ω) (d := d) (st0 := st0) (show j + 1 ≤ sch.order.length from hj) le_rfl
  have h2 : (runM sch ω d st0 sch.order.length).act = (sweepRunM sch ω d st0).st.activeSet := by
    unfold runM accM; rw [ofAcc_act, prefixAccM_length]
  rwa [h2, runM_succ hj] at h1

lemma term_first (j : ℕ) (hj : j < sch.order.length) (ha : (d sch.order[j]).accept = true) :
    ∀ i ≤ (sch.cfg sch.order[j]).numSlots, (runTileFreeM (sch.cfg sch.order[j])
      (prefixAccM sch ω d st0 j).st (prefixAccM sch ω d st0 j).mass
      (sch.signOf (prefixAccM sch ω d st0 j).st) sch.A_pass i (sch.seed sch.order[j] ω)).curSt.activeSetᶜ ⊆
        (sweepRunM sch ω d st0).st.activeSetᶜ := fun i hi => by
  refine Finset.compl_subset_compl.2 ?_
  have h1 := sweepRun_act_sub (ω := ω) (d := d) (st0 := st0) j hj
  unfold accM at h1
  rw [ofAcc_act, tileStepM_accept sch ω _ _ _ ha] at h1
  exact Finset.Subset.trans h1 (runFree_act_anti hi)

lemma term_retry (j : ℕ) (hj : j < sch.order.length) (ha : (d sch.order[j]).accept = false)
    (ω' : TileOmega P H (sch.retryCfg sch.order[j])) (hr : (d sch.order[j]).retry = some ω') :
    ∀ i ≤ (sch.retryCfg sch.order[j]).numSlots, (runTileFreeM (sch.retryCfg sch.order[j])
      (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j]) (prefixAccM sch ω d st0 j).mass
      (sch.signOf (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j])) sch.A_pass i ω').curSt.activeSetᶜ ⊆
        (sweepRunM sch ω d st0).st.activeSetᶜ := fun i hi => by
  refine Finset.compl_subset_compl.2 ?_
  have h1 := sweepRun_act_sub (ω := ω) (d := d) (st0 := st0) j hj
  unfold accM at h1
  rw [ofAcc_act, tileStepM_retry sch ω _ _ _ ha ω' hr] at h1
  exact Finset.Subset.trans h1 (runFree_act_anti hi)

end Generic

/-- **The constant of (R2)** for reference parameters: `P₀` gives the scale constants. -/
def runC (P₀ : ScaleParams) (A_pass : ℝ) : ℝ :=
  capC P₀.c_r P₀.C_r P₀.c_A P₀.C_A A_pass
    (max 33004 (max (24 / (3 / 4 * min P₀.c_r 12)) (2 * P₀.C_met)))

section Concrete

variable {P : ScaleParams} {H : HorizonConfig P}

/-- **Caps at every prefix of a finished trial of the schedule.** -/
theorem preCaps_sched (I : SchedInp P H) (s : Fin H.m) (i : Fin (I.grid s).nT) (aux : Bool)
    {CD A_pass Cin Rv η : ℝ} {hC : 0 ≤ schedC I.B} {hCD : 0 ≤ CD} {hA0 : 0 ≤ A_pass}
    {hCin : 0 ≤ Cin} {st1 : GlobalStageState H.L} {m : Torus3D H.L → ℝ}
    {σ₁ : Torus3D H.L → Bool} {ω : TileOmega P H (I.cfg s i aux)} {T' : Finset (Torus3D H.L)}
    (hF : DoneFit (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val))
      (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCin (clkOf H s.val))
      (I.cfg s i aux) A_pass Rv η)
    (h : DoneTrial (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val))
      (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCin (clkOf H s.val))
      (I.cfg s i aux) A_pass Rv η st1 m σ₁ ω T')
    (hN : DoneNum (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) hCin hA0 0 zero_lt_one (clkOf H s.val))
    (hfar : farB (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val)) A_pass *
      Real.exp (-((rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val)).c / 48 *
        H.clock s.val ^ (-5 : ℝ))) ≤ 1)
    {k : ℕ} (hk : k ≤ (I.cfg s i aux).numSlots) :
    PreCaps (I.cfg s i aux) (runC P A_pass)
      (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass k ω) := by
  set p := rowParOf P (schedC I.B) CD A_pass hC hCD hA0 with hp
  have ht0 := H.clock_pos s.val
  have hR₁ : ∀ x, x ∉ (I.cfg s i aux).Q_test → ∀ z ∈ (I.cfg s i aux).K_0,
      H.clock s.val ^ (-5 : ℝ) ≤ dR x z := fun x hx z hz => by
    have h1 := I.notMem_Qtest_nat s i aux hx hz
    have h2 : (ResetGeom.torusLinfDist H.L x z : ℝ) ≤ dR x z := by
      unfold dR; exact_mod_cast SchedInp.l1_ge_linf x z
    exact ((le_buf5 H s.val).trans (by exact_mod_cast h1.le)).trans h2
  have hNK : ((I.cfg s i aux).K_0.card : ℝ) ≤ (rowK p (clkOf H s.val)).N := hF.fits.card
  have hNS : ((I.cfg s i aux).numSlots : ℝ) ≤ (rowK p (clkOf H s.val)).N :=
    le_trans (by exact_mod_cast numSlots_le_card _) hNK
  have hlag := hN.lag _ _ hNS hNK
  have hC1 : (33004 : ℝ) ≤ doneC p := le_max_left _ _
  have hC2 : 24 / p.c₀ ≤ doneC p := (le_max_left _ _).trans (le_max_right _ _)
  have hC3 : p.Cmet ≤ doneC p := (le_max_right _ _).trans (le_max_right _ _)
  have hpre : PreFacts (I.cfg s i aux) A_pass (doneC p)
      (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass k ω) := by
    refine preFacts_of_outer (c₁ := p.c₀) (C_m := p.Cmet) hF h hR₁ (I.Q0_buffer s i aux) (by linarith)
      p.c₀_pos rfl ?_ ?_ hC2 hC3 ?_ hk
    · change p.Cmet * H.clock s.val ^ (-(103 / 100 : ℝ)) = p.Cmet * H.clock s.val ^ (-1.03 : ℝ)
      norm_num
    · exact (div_le_div_of_nonneg_right (by norm_num) p.c₀_pos.le).trans hC2
    · exact hlag.trans (mul_le_mul_of_nonneg_right hC1 (Real.rpow_pos_of_pos ht0 _).le)
  exact preCaps_of_done hF h hR₁ hfar rfl rfl le_rfl hk hpre

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  {F : SeedFam P_priv I pSite} {A_pass : ℝ}
  {signOf : GlobalStageState H.L → Torus3D H.L → Bool} {s : Fin H.m}
  {ω : FullOmega H.L H.m PrivCoord PrivVal} {d : ∀ k, TileDecision (sched F A_pass signOf s) k}
  {st0 : GlobalStageState H.L} {τ τ' hz : Torus3D H.L → Bool} {CD R₀ Rv η : ℝ}
  {hC : 0 ≤ schedC I.B} {hCD : 0 ≤ CD} {hA0 : 0 ≤ A_pass} {hCsp : 0 ≤ P.C_sp}

/-- **(R2) for one sweep**, from the inputs of the row sweep. -/
theorem committedCaps_of_inputs {Rd : ℕ} {H_in C_in : ℝ}
    (hI : RunInputs (sched F A_pass signOf s) ω d st0
      (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val))
      (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val))
      4096 Rd H_in C_in)
    (hT : SweepTruth (sched F A_pass signOf s) ω st0 τ τ' hz)
    (hCm : TrialsCommitted (sched F A_pass signOf s) ω d st0)
    (hS : SoundPrefixes (sched F A_pass signOf s) ω d st0)
    (hcs : CoordSmall P H η) (hrm : SweepRoomSmall P H R₀ Rv) (h0 : StageSites P H s.val R₀ η st0)
    (hfit : ∀ k aux, DoneFit (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val))
      (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val))
      (I.cfg s k aux) A_pass Rv η)
    (hN : DoneNum (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) hCsp hA0 0 zero_lt_one (clkOf H s.val))
    (hfar : farB (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val)) A_pass *
      Real.exp (-((rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val)).c / 48 *
        H.clock s.val ^ (-5 : ℝ))) ≤ 1) :
    CommittedCaps (sched F A_pass signOf s) ω d st0 (runC P A_pass) := by
  have hV := sched_valid F A_pass signOf s
  have hSw := fun j (hj : j < (sched F A_pass signOf s).order.length) =>
    swInv_prefixAccM (sched F A_pass signOf s) ω d st0 τ τ' hz hV hT hCm j hj.le
  have hES := fun j (hj : j < (sched F A_pass signOf s).order.length) =>
    entrySites_of_swInv ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
      (sched F A_pass signOf s) hcs (hfit _ false).fits.conv2 hrm h0 hT.entry (hSw j hj)
      (fun v hv => (todoAt_slot hV hj (List.mem_toFinset.mpr hv)).1)
      ((sched F A_pass signOf s).signOf (prefixAccM (sched F A_pass signOf s) ω d st0 j).st)
      (fun v => hT.sign_rule _ v)
  have htwo := fun j (hj : j < (sched F A_pass signOf s).order.length) =>
    fun v (hv : v ∈ (prefixAccM (sched F A_pass signOf s) ω d st0 j).st.activeSet) =>
    (((hSw j hj) v).mass_cases (by simpa [GlobalStageState.activeSet] using hv)).imp And.right And.right
  constructor
  · intro j hj ha n hn
    have hD : DoneTrial (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val))
        (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val))
        (I.cfg s (sched F A_pass signOf s).order[j] false) A_pass Rv η
        (prefixAccM (sched F A_pass signOf s) ω d st0 j).st
        (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass
        ((sched F A_pass signOf s).signOf (prefixAccM (sched F A_pass signOf s) ω d st0 j).st)
        ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω)
        (sweepRunM (sched F A_pass signOf s) ω d st0).st.activeSetᶜ :=
      ⟨hI.entry_all j hj.le, hES j hj, (hS j hj).accept_outer ha, htwo j hj, term_first j hj ha, hI.metric⟩
    exact preCaps_sched I s _ false (hfit _ false) hD hN hfar hn
  · intro j hj ha ω' hr n hn
    have hroll : (rollbackM (sched F A_pass signOf s) (prefixAccM (sched F A_pass signOf s) ω d st0 j)
        (sched F A_pass signOf s).order[j]).activeSet =
          (prefixAccM (sched F A_pass signOf s) ω d st0 j).st.activeSet := markPending_active _ _
    have hD : DoneTrial (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val))
        (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val))
        (I.cfg s (sched F A_pass signOf s).order[j] true) A_pass Rv η
        (rollbackM (sched F A_pass signOf s) (prefixAccM (sched F A_pass signOf s) ω d st0 j)
          (sched F A_pass signOf s).order[j])
        (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass
        ((sched F A_pass signOf s).signOf (rollbackM (sched F A_pass signOf s)
          (prefixAccM (sched F A_pass signOf s) ω d st0 j) (sched F A_pass signOf s).order[j]))
        ω' (sweepRunM (sched F A_pass signOf s) ω d st0).st.activeSetᶜ := by
      refine ⟨(hI.entry_all j hj.le).markPending _, ?_, (hS j hj).retry_outer ha ω' hr,
        fun v hv => htwo j hj v (hroll ▸ hv), term_retry j hj ha ω' hr, hI.metric⟩
      refine entrySites_retry (hES j hj) _ (fun v => hT.sign_rule _ v) (fun v => hT.sign_rule _ v)
        fun v hv => ?_
      have h1 : v ∈ ((sched F A_pass signOf s).retryCfg (sched F A_pass signOf s).order[j]).Q_tile :=
        List.mem_toFinset.mpr hv
      rw [hV.retry_slots] at h1
      exact List.mem_toFinset.mp h1
    exact preCaps_sched I s _ true (hfit _ true) hD hN hfar hn

end Concrete

set_option maxHeartbeats 1600000 in
/-- **(R2) along the stored run**, below one clock chosen before the horizon. -/
theorem exists_committedCaps_stored (P₀ : ScaleParams) (B₀ : ℕ) (A_pass : ℝ) (hA : 1 ≤ A_pass)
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
          CommittedCaps sc ω (dd E) (st_in E) (runC P₀ A_pass) := by
  have hA0 : 0 ≤ A_pass := zero_le_one.trans hA
  have hC₀ : 0 ≤ schedC B₀ := zero_le_one.trans (one_le_schedC B₀)
  obtain ⟨t₁, h1, -, h⟩ := exists_rowSmall P₀ (schedC B₀) A_pass hC₀ hA0 hCsp₀
  obtain ⟨t₂, h2, hnum⟩ := exists_doneNum P₀ hCsp₀ hA0 (rowCD_nn P₀) zero_lt_one B₀ hC₀
  obtain ⟨t₃, h3, hfarN⟩ := exists_farB_small (rowParOf P₀ (schedC B₀) (rowCD P₀) A_pass hC₀ (rowCD_nn P₀) hA0)
    hA0
  refine ⟨min (min t₁ (min t₂ t₃)) (min (schedTstar B₀) (swClock B₀ 4096)),
    lt_min (lt_min h1 (lt_min h2 h3)) (lt_min (schedTstar_pos B₀) (swClock_pos B₀ 4096)), ?_⟩
  intro P H e1 e2 e3 e4 e5 e6 hAg hAw hlam hhalf Ic π PrivCoord _ _ PrivVal _ _ P_priv I pSite F RL K Qx
    ω s st_in prevCuts Rv η hIB hc0 hcs hrm hsm hη hsw hnumI hin D sc dd E hE hn hS' hretry
  subst hIB
  have hs : H.clock s ≤ _ := (GapC.clock_le_zero H s).trans hc0
  have k1 := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have k2 := hs.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have k3 := hs.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ht : H.clock s ≤ schedTstar I.B := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsc : H.clock 0 ≤ swClock I.B 4096 := hc0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCsp : 0 ≤ P.C_sp := by rw [e6]; exact hCsp₀
  have hCDe : rowCD P = rowCD P₀ := by unfold rowCD cShift cAux; rw [e2, e4]
  have hp : rowParOf P (schedC I.B) (rowCD P) A_pass hC₀ (rowCD_nn P) hA0 =
      rowParOf P₀ (schedC I.B) (rowCD P₀) A_pass hC₀ (rowCD_nn P₀) hA0 := by
    unfold rowParOf; simp only [e1, e2, e3, e4, e5, hCDe]
  have hn' := mem_execCuts_of_prev hn
  have hO := schedOK_stored (RL := RL) (K := K) ω s
  have hB := (hin.1.1 E hE hn').1
  have hb := hB.buf
  have hT := sweepTruth_of_entry (sched F A_pass stageSign s) ω hsw hb hO.rule hO.seed
    (hin.1.2.sign_cons E hE hn') (hin.2.aux E hE hn')
  have hS : SoundPrefixes sc ω (D.dec ω s st_in E) (st_in E) := hS'
  have hCm := committed_of_sound hO hS hretry
  have hSm := h P H s.val hCsp e1 e2 e3 e4 e5 e6 k1
  have hsites := stageSites_of_buffered hb (coordMargin_Bf Ic π s hη) (hin.1.2.clock_eq E hE hn')
    hT.entry_aux
  have hR := runInputs_sched F A_pass stageSign s ω (D.dec ω s st_in E) (st_in E) hSm ht hA hAg hAw hlam
    hhalf (rowCD_ge H s.val hlam) hcs hrm hsm hb.legal hb.stage_eq hsites hT
    hCm hS (metricSweep_sound F A_pass stageSign s ω (D.dec ω s st_in E) (st_in E) hS hnumI ht hsc hB.met)
  have hN : DoneNum (rowParOf P (schedC I.B) (rowCD P) A_pass hC₀ (rowCD_nn P) hA0) hCsp hA0 0 zero_lt_one
      (clkOf H s.val) := by
    have hrow := hSm
    rw [hp] at hrow ⊢
    have h4 := hnum (clkOf H s.val) k2
    simp only [← e6] at h4
    exact h4 hrow
  have hfar := hfarN (clkOf H s.val) k3
  rw [← hp] at hfar
  have hfit : ∀ k aux, DoneFit (rowK (rowParOf P (schedC I.B) (rowCD P) A_pass hC₀ (rowCD_nn P) hA0)
      (clkOf H s.val)) (rowR (rowParOf P (schedC I.B) (rowCD P) A_pass hC₀ (rowCD_nn P) hA0) CH_nn hCsp
      (clkOf H s.val)) (I.cfg s k aux) A_pass Rv η := fun k aux =>
    ⟨hR.hL, hA, max_le (hSm.green.trans hAg) (hSm.pass.trans hAw), hcs,
      trialFits_sched A_pass s hlam hhalf (rowCD_ge H s.val hlam) hSm k aux (hsm k aux).1 (hsm k aux).2.1
        (hsm k aux).2.2⟩
  have hrC : runC P₀ A_pass = runC P A_pass := by unfold runC; rw [e1, e2, e3, e4, e5]
  rw [hrC]
  exact committedCaps_of_inputs hR hT hCm hS hcs hrm hsites hfit hN hfar

lemma one_le_runC (P₀ : ScaleParams) {A_pass : ℝ} (hA : 0 ≤ A_pass) : 1 ≤ runC P₀ A_pass := by
  have hCr := C_r_pos P₀
  have hCA := C_A_pos P₀
  have hcr := P₀.hcr_pos
  have hcA := P₀.hcA_pos
  have h1 : (33004 : ℝ) ≤ max 33004 (max (24 / (3 / 4 * min P₀.c_r 12)) (2 * P₀.C_met)) := le_max_left _ _
  unfold runC capC
  set M := max (33004 : ℝ) (max (24 / (3 / 4 * min P₀.c_r 12)) (2 * P₀.C_met))
  have h2 : 0 ≤ P₀.c_r⁻¹ + P₀.C_r + P₀.c_A⁻¹ + P₀.C_A + (A_pass + 1) + (P₀.C_A * A_pass + 2) / P₀.c_A +
      (M + (P₀.C_r + P₀.C_r / P₀.c_A)) / P₀.c_A := by
    have : 0 ≤ M := by linarith
    positivity
  linarith

section Exec

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H}
  {pSite : PrivCoord → Torus3D H.L} {F : SeedFam P_priv I pSite} {A_pass : ℝ}

/-- The caps in the objects of the stored execution. -/
lemma caps_exec {RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s} {rad : Fin H.m → ℝ}
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m} {st : ℝ → GlobalStageState H.L} {E C : ℝ}
    (h : CommittedCaps (sched F A_pass stageSign s) ω
      (sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E) (st E) C) :
    CommittedCaps ((storedExec RL rad).sched s) ω ((storedExec RL rad).dec ω s st E) (st E) C := h

end Exec

section Skel

open Set

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- **Row: the caps (R2)** of the stored run at every entering family with the buffer. -/
def CapsRow {k : Consts3 ha hab hb} (z : Hz k) (T : StoredData z.I) (C : ℝ) : Prop :=
  ∀ ω (s : Fin z.H.m) st_in prevCuts, Buf3 z T s ω st_in prevCuts → ∀ E ∈ Ioo z.P.u z.P.v,
    E ∉ (execCutsM (Ex3 z T) ω s st_in prevCuts : Set ℝ) →
    CommittedCaps ((Ex3 z T).sched s) ω ((Ex3 z T).dec ω s st_in E) (st_in E) C

/-- **`CapsRow` in full**, from soundness and retry. `t₀` depends on the band, `q`, `Cin` only, and so does the
constant. -/
theorem exists_capsRow (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) {Cin : ℝ} (hCin : 0 ≤ Cin)
    (hsp : 2 * stage0Csp ≤ Cin) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ k : Consts3 ha hab hb, k.q = q → k.Cin = Cin →
      k.R₀ = CrB + 1 → k.η = etaB a b →
      ∀ (z : Hz k) (T : StoredData z.I), z.H.clock 0 ≤ t₀ → SoundRow z T → RetryRow z T →
        CapsRow z T (runC (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) (aPass3 Cin)) := by
  have hsp0 : (0 : ℝ) ≤ 2 * stage0Csp := by unfold stage0Csp stage0Cdec; norm_num
  obtain ⟨g1, g2⟩ := aPass3_row hCin
  obtain ⟨t₀, h1, h⟩ := exists_committedCaps_stored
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
  have q3 := h z.P z.H rfl rfl rfl rfl rfl rfl g1 hw hSF.lam_one hSF.lam_half z.Ic
    k.π _ _ _ z.I _ (privFam z.I) (RL3 z T) k.Kr _ ω s st_in prevCuts k.R (etaB a b) rfl
    ht hSF.coord hSF.room (fun j aux => hSF.tileSmall (z.I.cfg s j aux) le_rfl)
    (etaB_margin ha hab hb k.q k.hq_lo k.hq_lt1 4096 (by norm_num) exp3_pos z.σ z.hσ0
      (z.hσ_lt.trans_le (min_le_right _ _))) hF.small.sweep hF.install hB E hE hn
    (hsound ω s st_in prevCuts hB E hE hn) (hretry ω s st_in prevCuts hB E hE hn)
  exact caps_exec q3

lemma StageView.caps {k : Consts3 ha hab hb} {z : Hz k} {T : StoredData z.I} {C : ℝ} (hR : CapsRow z T C)
    {ω : z.Om} {n : ℕ} {hn : n + 1 ≤ z.H.m} {st : ℝ → GlobalStageState z.H.L} {cuts : Finset ℝ} {E : ℝ}
    {N : GlobalStageState z.H.L} (V : StageView z T ω n hn st cuts E N) (hE : E ∈ Ioo z.P.u z.P.v) :
    CommittedCaps ((Ex3 z T).sched ⟨n, hn⟩) ω ((Ex3 z T).dec ω ⟨n, hn⟩ st E) (st E) C :=
  hR ω ⟨n, hn⟩ st cuts V.buf E hE V.off

/-- **(R2) for the finished run**, for all constants `k` with the given `q`, `Cin`, with the row radius and the margin
of the finished proof, and with a clock threshold below `t₀`. `t₀` depends on the band, `q`, `Cin` only; the constant of
`FinR2 k` is `runC` of the band parameters at `q` and of `aPass3 Cin`. -/
theorem exists_finR2 (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) {Cin : ℝ} (hCin : 0 ≤ Cin)
    (hsp : 2 * stage0Csp ≤ Cin) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ k : Consts3 ha hab hb, k.q = q → k.Cin = Cin →
      k.R₀ = CrB + 1 → k.η = etaB a b → (∀ t, k.Ex t → t ≤ t₀) → FinR2 k := by
  obtain ⟨t₀, h0, h⟩ := exists_capsRow (ha := ha) (hab := hab) (hb := hb) q hq_lo hq_lt1 hCin hsp
  refine ⟨t₀, h0, fun k eq ei hR hη hEx => ?_⟩
  refine ⟨runC (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) (aPass3 Cin),
    one_le_runC _ (zero_le_one.trans (aPass3_ge_one hCin)), ?_⟩
  intro z T L h1 h2 h3 h4 h5 G ω n hn E hE hc
  have hz : z.H.clock 0 ≤ t₀ := (hEx _ (z.facts.extra 0).1)
  have q3 := (run_stageView L h1 h2 h3 h4 h5 G ω n hn hE hc).caps (h k eq ei hR hη z T hz h1 h2) hE
  with_reducible exact q3

end Skel

end

end Anderson3D.AugSweep
