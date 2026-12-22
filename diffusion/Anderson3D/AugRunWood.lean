import Anderson3D.AugRunCapsRun

/-!
# (R3'): the change of the inverse during one committed trial

`Near C e0 e`: the state `e` of a trial against its entering state `e0`. The set `S` is `e.editedSet`, the sites on which
`GapLoc.cumDivisor` is formed. It lies in the active set of the entry and in `K_0`, and for ALL sites `i`, `l`

  `|G_e i l - G_e0 i l| <= C (sum_{a in S} |G_e0 i a|) (sum_{b in S} |G_e0 b l|)`.

There is no loss `t^-100`: the bound does not use the divisor. It comes from the two-sided formula
`G' = G - G D G + G D G' D G` (`resolvent_change_le`), the bound of the change `D` of the diagonal, and the bound of `G'` on
`S`, which holds at every prefix of a finished trial (`TrialCaps.mid`, `TrialCaps.diag`).

* `near_of_done`: `Near` at every prefix of a finished trial.
* `CommittedAll`: a property of all committed trials of one sweep, first trials and retries.
* `committedAll_of_inputs`, `exists_committedAll_stored`: what holds for every finished trial holds for all committed
  trials of the stored run.
* `exists_nearRow`: `PreCaps` and `Near` at every prefix of every committed trial along the stored run, for small `λ` and
  small clocks. The conditions and the constants depend on the band, `q`, `Cin` only.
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
open AndersonTools TrialUpdates Filter Topology

noncomputable section

section Trial

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- **(R3')** The state `e` of a trial against its entering state `e0`; `S = e.editedSet`. -/
structure Near (C : ℝ) (e0 e : TileExecState P H T) : Prop where
  act : e.curSt.activeSet ⊆ e0.curSt.activeSet
  S_act : e.editedSet ⊆ e0.curSt.activeSet
  S_K0 : e.editedSet ⊆ T.K_0
  /-- off `S` nothing has changed -/
  off : ∀ i, i ∉ e.editedSet → e.curSt.site i = e0.curSt.site i ∧ e.portMass i = e0.portMass i
  /-- on `S` the diagonal has changed by at most `C` -/
  diag : ∀ i, ‖tilePhysDiag T e i - tilePhysDiag T e0 i‖ ≤ C
  diff : ∀ i j, ‖e.fullG i j - e0.fullG i j‖ ≤
    C * ((∑ a ∈ e.editedSet, ‖e0.fullG i a‖) * ∑ b ∈ e.editedSet, ‖e0.fullG b j‖)

variable {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ}
  {σ₀ : Torus3D H.L → Bool} {A_pass : ℝ} {ω : TileOmega P H T}

/-- The constant of `Near`: `D` bounds half the change of the diagonal, `2 A` the inverse on `K_0`. -/
def nearC (D A : ℝ) : ℝ := 2 * D + (2 * D) ^ 2 * (2 * A)

/-- **(R3') at every prefix of a finished trial.** -/
theorem near_of_done {K : RowConst} {R : RunConst} {Rv η : ℝ} (hF : DoneFit K R T A_pass Rv η)
    {T' : Finset (Torus3D H.L)} (h : DoneTrial K R T A_pass Rv η st0 mass0 σ₀ ω T') {k : ℕ} (hk : k ≤ T.numSlots) :
    Near (nearC K.B_D A_pass) (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω) (runTileFreeM T st0 mass0 σ₀ A_pass k ω) := by
  have hA0 : 0 ≤ A_pass := zero_le_one.trans hF.A_ge
  have hBD := K.hBD
  have hcap := done_caps zero_lt_one hA0 hF h
  have hTr := tracked_runTileFreeM T st0 mass0 σ₀ A_pass k ω
  have hiok : ExecOK T (initTileExecStateM T st0 mass0 σ₀) := init_execOK h.entry σ₀
  have hok := hcap.ok k hk
  have hr0 : runTileFreeM T st0 mass0 σ₀ A_pass 0 ω = initTileExecStateM T st0 mass0 σ₀ := rfl
  have hiact : (initTileExecStateM T st0 mass0 σ₀).curSt.activeSet = st0.activeSet := init_act _ _ _ _
  rw [hr0]
  set ini := initTileExecStateM T st0 mass0 σ₀ with hini
  set fin := runTileFreeM T st0 mass0 σ₀ A_pass k ω with hfin
  have hop : tilePhysOp T fin = tilePhysOp T ini +
      Matrix.diagonal (fun x => tilePhysDiag T fin x - tilePhysDiag T ini x) := by
    unfold tilePhysOp
    rw [hTr.E_eq, ← Matrix.diagonal_sub]; abel
  have hG' := hok.hHG
  rw [hop] at hG'
  have hD0 : ∀ x, x ∉ fin.editedSet → tilePhysDiag T fin x - tilePhysDiag T ini x = 0 := fun x hx => by
    obtain ⟨g1, g2⟩ := hTr.off x hx
    unfold tilePhysDiag
    rw [g1, g2, sub_self]
  have hD : ∀ x, ‖tilePhysDiag T fin x - tilePhysDiag T ini x‖ ≤ 2 * K.B_D := fun x => by
    have g1 := hcap.diag k hk x
    have g2 := hcap.diag 0 (Nat.zero_le _) x
    rw [hr0] at g2
    rw [ofExec_diag] at g1 g2
    have e : tilePhysDiag T fin x - tilePhysDiag T ini x =
        (tilePhysDiag T fin x - (ofAcc T.t st0 mass0).diag x) -
          (tilePhysDiag T ini x - (ofAcc T.t st0 mass0).diag x) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add g1 g2).trans (le_of_eq ?_))
    change 2 * K.B_D / 2 + 2 * K.B_D / 2 = _
    ring
  have hEact : ∀ x ∈ fin.editedSet, x ∈ st0.activeSet := fun x hx => hiact ▸ hTr.edit_act hx
  refine ⟨hTr.act, hTr.edit_act, hTr.edit_K0, hTr.off, fun x => (hD x).trans ?_, fun i j => ?_⟩
  · unfold nearC; exact le_add_of_nonneg_right (by positivity)
  · exact resolvent_change_le hiok.hHG hG' hD0 (by positivity) (fun x _ => hD x) (show 0 ≤ 2 * A_pass by positivity)
      (fun a ha b hb => hcap.mid k hk a (hTr.edit_K0 ha) (hEact a ha) b (hTr.edit_K0 hb) (hEact b hb)) i j

lemma Near.mono {C C' : ℝ} {e0 e : TileExecState P H T} (h : Near C e0 e) (hC : C ≤ C') : Near C' e0 e :=
  ⟨h.act, h.S_act, h.S_K0, h.off, fun i => (h.diag i).trans hC, fun i j => (h.diff i j).trans
    (mul_le_mul_of_nonneg_right hC (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)))⟩

end Trial

section Committed

variable {P : ScaleParams} {H : HorizonConfig P}

/-- A property of a trial: of its tile and of the states of its run without stops. -/
abbrev TrialProp (P : ScaleParams) (H : HorizonConfig P) (s : ℕ) : Type :=
  ∀ {l : ℕ} (T : TileConfig P H s l), (ℕ → TileExecState P H T) → Prop

/-- **The property `Q` holds for every committed trial** of the sweep, first trial or retry; the runs are those of
`CommittedCaps`. -/
structure CommittedAll {s : ℕ} {Ω : Type} (Q : TrialProp P H s) (sch : SweepSchedule P H Ω s) (ω : Ω)
    (d : ∀ k, TileDecision sch k) (st0 : GlobalStageState H.L) : Prop where
  first : ∀ j (hj : j < sch.order.length), (d sch.order[j]).accept = true →
    Q (sch.cfg sch.order[j]) fun n =>
      runTileFreeM (sch.cfg sch.order[j]) (prefixAccM sch ω d st0 j).st (prefixAccM sch ω d st0 j).mass
        (sch.signOf (prefixAccM sch ω d st0 j).st) sch.A_pass n (sch.seed sch.order[j] ω)
  retry : ∀ j (hj : j < sch.order.length), (d sch.order[j]).accept = false →
    ∀ ω', (d sch.order[j]).retry = some ω' →
      Q (sch.retryCfg sch.order[j]) fun n =>
        runTileFreeM (sch.retryCfg sch.order[j]) (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j])
          (prefixAccM sch ω d st0 j).mass
          (sch.signOf (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j])) sch.A_pass n ω'

lemma CommittedAll.imp {s : ℕ} {Ω : Type} {Q Q' : TrialProp P H s} {sch : SweepSchedule P H Ω s} {ω : Ω}
    {d : ∀ k, TileDecision sch k} {st0 : GlobalStageState H.L} (h : CommittedAll Q sch ω d st0)
    (hQ : ∀ {l : ℕ} (T : TileConfig P H s l) (r : ℕ → TileExecState P H T), Q T r → Q' T r) :
    CommittedAll Q' sch ω d st0 :=
  ⟨fun j hj ha => hQ _ _ (h.first j hj ha), fun j hj ha ω' hr => hQ _ _ (h.retry j hj ha ω' hr)⟩

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  {F : SeedFam P_priv I pSite} {A_pass : ℝ}
  {signOf : GlobalStageState H.L → Torus3D H.L → Bool} {s : Fin H.m}
  {ω : FullOmega H.L H.m PrivCoord PrivVal} {d : ∀ k, TileDecision (sched F A_pass signOf s) k}
  {st0 : GlobalStageState H.L} {τ τ' hz : Torus3D H.L → Bool} {R₀ Rv η : ℝ}

/-- **What holds for every finished trial holds for all committed trials**, from the inputs of the row sweep. -/
theorem committedAll_of_inputs {K : RowConst} {R : RunConst} {Rd : ℕ} {H_in C_in : ℝ} {Q : TrialProp P H s.val}
    (hI : RunInputs (sched F A_pass signOf s) ω d st0 K R 4096 Rd H_in C_in)
    (hT : SweepTruth (sched F A_pass signOf s) ω st0 τ τ' hz)
    (hCm : TrialsCommitted (sched F A_pass signOf s) ω d st0)
    (hS : SoundPrefixes (sched F A_pass signOf s) ω d st0)
    (hcs : CoordSmall P H η) (hrm : SweepRoomSmall P H R₀ Rv) (h0 : StageSites P H s.val R₀ η st0)
    (hfit : ∀ k aux, DoneFit K R (I.cfg s k aux) A_pass Rv η)
    (hQ : ∀ k aux st1 m σ₁ (ω' : TileOmega P H (I.cfg s k aux)) T',
      DoneTrial K R (I.cfg s k aux) A_pass Rv η st1 m σ₁ ω' T' →
      Q (I.cfg s k aux) fun n => runTileFreeM (I.cfg s k aux) st1 m σ₁ A_pass n ω') :
    CommittedAll Q (sched F A_pass signOf s) ω d st0 := by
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
  · intro j hj ha
    have hD : DoneTrial K R (I.cfg s (sched F A_pass signOf s).order[j] false) A_pass Rv η
        (prefixAccM (sched F A_pass signOf s) ω d st0 j).st
        (prefixAccM (sched F A_pass signOf s) ω d st0 j).mass
        ((sched F A_pass signOf s).signOf (prefixAccM (sched F A_pass signOf s) ω d st0 j).st)
        ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω)
        (sweepRunM (sched F A_pass signOf s) ω d st0).st.activeSetᶜ :=
      ⟨hI.entry_all j hj.le, hES j hj, (hS j hj).accept_outer ha, htwo j hj, term_first j hj ha, hI.metric⟩
    exact hQ _ false _ _ _ _ _ hD
  · intro j hj ha ω' hr
    have hroll : (rollbackM (sched F A_pass signOf s) (prefixAccM (sched F A_pass signOf s) ω d st0 j)
        (sched F A_pass signOf s).order[j]).activeSet =
          (prefixAccM (sched F A_pass signOf s) ω d st0 j).st.activeSet := markPending_active _ _
    have hD : DoneTrial K R (I.cfg s (sched F A_pass signOf s).order[j] true) A_pass Rv η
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
    exact hQ _ true _ _ _ _ _ hD

end Committed

/-- The caps `PreCaps` with constant `C` and the change `Near` with constant `C'` at every prefix, as a property of a
trial. -/
def NearAll {P : ScaleParams} {H : HorizonConfig P} {s : ℕ} (C C' : ℝ) : TrialProp P H s :=
  fun T r => ∀ n ≤ T.numSlots, PreCaps T C (r n) ∧ Near C' (r 0) (r n)

set_option maxHeartbeats 1600000 in
/-- **(R2) and (R3') along the stored run**, below one clock chosen before the horizon; hypotheses as in
`exists_committedCaps_stored`. -/
theorem exists_near_stored (P₀ : ScaleParams) (B₀ : ℕ) (A_pass : ℝ) (hA : 1 ≤ A_pass)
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
          CommittedAll (NearAll (runC P₀ A_pass) (nearC (rowCD P₀) A_pass)) sc ω (dd E) (st_in E) := by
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
  have hfit : ∀ k aux, DoneFit (rowK (rowParOf P (schedC I.B) (rowCD P) A_pass hC₀ (rowCD_nn P) hA0)
      (clkOf H s.val)) (rowR (rowParOf P (schedC I.B) (rowCD P) A_pass hC₀ (rowCD_nn P) hA0) CH_nn hCsp
      (clkOf H s.val)) (I.cfg s k aux) A_pass Rv η := fun k aux =>
    ⟨hR.hL, hA, max_le (hSm.green.trans hAg) (hSm.pass.trans hAw), hcs,
      trialFits_sched A_pass s hlam hhalf (rowCD_ge H s.val hlam) hSm k aux (hsm k aux).1 (hsm k aux).2.1
        (hsm k aux).2.2⟩
  have hN : DoneNum (rowParOf P (schedC I.B) (rowCD P) A_pass hC₀ (rowCD_nn P) hA0) hCsp hA0 0 zero_lt_one
      (clkOf H s.val) := by
    have hrow := hSm
    rw [hp] at hrow ⊢
    have h4 := hnum (clkOf H s.val) k2
    simp only [← e6] at h4
    exact h4 hrow
  have hfar := hfarN (clkOf H s.val) k3
  rw [← hp] at hfar
  have hrC : runC P₀ A_pass = runC P A_pass := by unfold runC; rw [e1, e2, e3, e4, e5]
  rw [← hCDe, hrC]
  exact committedAll_of_inputs hR hT hCm hS hcs hrm hsites hfit
    fun k aux st1 m σ₁ ω' T' hD n hn =>
      ⟨preCaps_sched I s k aux (hfit k aux) hD hN hfar hn, near_of_done (hfit k aux) hD hn⟩

section Exec

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H}
  {pSite : PrivCoord → Torus3D H.L} {F : SeedFam P_priv I pSite} {A_pass : ℝ}

/-- `CommittedAll` in the objects of the stored execution. -/
lemma all_exec {RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s} {rad : Fin H.m → ℝ}
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m} {st : ℝ → GlobalStageState H.L} {E : ℝ}
    {Q : TrialProp P H s.val}
    (h : CommittedAll Q (sched F A_pass stageSign s) ω
      (sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E) (st E)) :
    CommittedAll Q ((storedExec RL rad).sched s) ω ((storedExec RL rad).dec ω s st E) (st E) := h

end Exec

section Skel

open Set

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- **Row: (R2) and (R3')** at every prefix of every committed trial, at every entering family with the buffer. -/
def NearRow {k : Consts3 ha hab hb} (z : Hz k) (T : StoredData z.I) (C C' : ℝ) : Prop :=
  ∀ ω (s : Fin z.H.m) st_in prevCuts, Buf3 z T s ω st_in prevCuts → ∀ E ∈ Ioo z.P.u z.P.v,
    E ∉ (execCutsM (Ex3 z T) ω s st_in prevCuts : Set ℝ) →
    CommittedAll (NearAll C C') ((Ex3 z T).sched s) ω ((Ex3 z T).dec ω s st_in E) (st_in E)

/-- The constant of `Near` along the run: it does not depend on `q`. -/
def runNearC (Cin : ℝ) : ℝ := nearC (2 + 2 * (9 + CrB)) (aPass3 Cin)

/-- **`NearRow` in full**, from soundness and retry. The conditions on `λ` and on the clocks and the two constants depend
on the band, `q`, `Cin` only. No condition on the fields `R₀`, `η` of `k`. -/
theorem exists_nearRow (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) {Cin : ℝ} (hCin : 0 ≤ Cin)
    (hsp : 2 * stage0Csp ≤ Cin) :
    ∃ (ℓ₀ : ℝ) (Ex₀ : ℝ → Prop), 0 < ℓ₀ ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), Ex₀ t) ∧
      ∀ k : Consts3 ha hab hb, k.q = q → k.Cin = Cin →
      ∀ (z : Hz k) (T : StoredData z.I), z.H.lam ≤ ℓ₀ → (∀ s, Ex₀ (z.H.clock s)) → SoundRow z T → RetryRow z T →
        NearRow z T (runC (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) (aPass3 Cin)) (runNearC Cin) := by
  have hsp0 : (0 : ℝ) ≤ 2 * stage0Csp := by unfold stage0Csp stage0Cdec; norm_num
  obtain ⟨g1, g2⟩ := aPass3_row hCin
  obtain ⟨t₀, h1, h⟩ := exists_near_stored
    (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) Freedman.BPar (aPass3 Cin) (aPass3_ge_one hCin)
    hsp0
  obtain ⟨η, ℓ₀, -, -, hℓ, Ex₁, hEx, hη⟩ := exists_eta_band ha hab hb q hq_lo hq_lt1 4096 (by norm_num)
    (zero_le_one.trans (aPass3_ge_one hCin))
  refine ⟨ℓ₀, fun t => Ex₁ t ∧ t ≤ t₀, hℓ, hEx.and
    (Filter.mem_of_superset (Ioc_mem_nhdsGT h1) fun _ h => h.2), ?_⟩
  intro k eq ei z T hl ht hsound hretry
  subst eq ei
  have hSF := (k.num z.σ z.hσ0 z.hσ_lt z.H).2.2.1
  have hF := z.facts
  have hw : (2 * z.P.C_sp + 1) / min z.P.c_A 1 ≤ aPass3 k.Cin := by
    refine le_trans ?_ g2
    change (2 * (2 * stage0Csp) + 1) / min (1 / 2 : ℝ) 1 ≤ _
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  obtain ⟨r1, r2⟩ := hη exp3 exp3_pos z.σ z.hσ0 (z.hσ_lt.trans_le (min_le_right _ _)) z.H
  obtain ⟨r3, r4, r5⟩ := r2 hl fun s => (ht s).1
  have hCD : nearC (rowCD (bandRef ha hab hb k.q hq_lo hq_lt1 4096 (by norm_num))) (aPass3 k.Cin) = runNearC k.Cin := by
    unfold runNearC
    congr 1
    change 2 + 2 * ((2 + 3) + 2 + 1 + 1 + CrB) = _
    ring
  intro ω s st_in prevCuts hB E hE hn
  have q3 := h z.P z.H rfl rfl rfl rfl rfl rfl g1 hw hSF.lam_one hSF.lam_half z.Ic
    k.π _ _ _ z.I _ (privFam z.I) (RL3 z T) k.Kr _ ω s st_in prevCuts _ η rfl
    (ht 0).2 r3 r4 (fun j aux => r5 (z.I.cfg s j aux) le_rfl) r1 hF.small.sweep hF.install hB E hE hn
    (hsound ω s st_in prevCuts hB E hE hn) (hretry ω s st_in prevCuts hB E hE hn)
  rw [hCD] at q3
  exact all_exec q3

lemma StageView.near {k : Consts3 ha hab hb} {z : Hz k} {T : StoredData z.I} {C C' : ℝ} (hR : NearRow z T C C')
    {ω : z.Om} {n : ℕ} {hn : n + 1 ≤ z.H.m} {st : ℝ → GlobalStageState z.H.L} {cuts : Finset ℝ} {E : ℝ}
    {N : GlobalStageState z.H.L} (V : StageView z T ω n hn st cuts E N) (hE : E ∈ Ioo z.P.u z.P.v) :
    CommittedAll (NearAll C C') ((Ex3 z T).sched ⟨n, hn⟩) ω ((Ex3 z T).dec ω ⟨n, hn⟩ st E) (st E) :=
  hR ω ⟨n, hn⟩ st cuts V.buf E hE V.off

end Skel

end

end Anderson3D.AugSweep
