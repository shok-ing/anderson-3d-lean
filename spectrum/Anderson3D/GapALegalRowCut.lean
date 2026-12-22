import Anderson3D.GapALegalRowInput

/-!
# Part A, O3: the row sweep up to a position `j`, from facts about the tiles before `j` only

The prestate of tile `j` may use the tiles before `j`, but not tile `j` itself. `cutDec d j` keeps the
decisions before position `j`; from `j` on no trial is committed.

* `prefixAccM_cut`: the accumulators up to `j` do not change.
* `swInv_before`: the site invariant at `j` from the decisions before `j`.
* `metricSweep_cut`: the metric data for the cut decisions; only the alarms before `j` enter.
* `runInputs_cut`: **`RunInputs` for the cut decisions**, with the constants of `runInputs_sched`.
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.Multiscale Anderson3D.GapAJoin
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

section Cut

variable {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s} {ω : Ω} {st0 : GlobalStageState H.L}

/-- The decisions before position `j`; from `j` on no trial is committed. -/
def cutDec (d : ∀ k, TileDecision sch k) (j : ℕ) (k : Fin sch.nT) : TileDecision sch k :=
  if k ∈ sch.order.take j then d k else ⟨false, none⟩

variable {d : ∀ k, TileDecision sch k} {j : ℕ}

lemma cutDec_lt {i : ℕ} (hi : i < sch.order.length) (hij : i < j) :
    cutDec d j sch.order[i] = d sch.order[i] :=
  ite_eq_left (List.mem_take_iff_getElem.2 ⟨i, by omega, rfl⟩)

lemma cutDec_ge (hnd : sch.order.Nodup) {i : ℕ} (hi : i < sch.order.length) (hij : j ≤ i) :
    cutDec d j sch.order[i] = ⟨false, none⟩ := by
  refine ite_eq_right fun h => ?_
  obtain ⟨n, hn, he⟩ := List.mem_take_iff_getElem.1 h
  have := (hnd.getElem_inj_iff (hi := by omega) (hj := hi)).1 he
  omega

/-- **The accumulators up to `j` do not change.** -/
theorem prefixAccM_cut : ∀ i ≤ j, i ≤ sch.order.length →
    prefixAccM sch ω (cutDec d j) st0 i = prefixAccM sch ω d st0 i := by
  intro i
  induction i with
  | zero => intro _ _; rfl
  | succ i ih =>
    intro hij hi
    rw [prefixAccM_succ sch ω _ st0 i hi, prefixAccM_succ sch ω _ st0 i hi, ih (by omega) (by omega),
      cutDec_lt hi hij]

variable {τ τ' hz : Torus3D H.L → Bool}

/-- **The site invariant at `j`** from the decisions before `j`. -/
theorem swInv_before (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' hz)
    (hal : ∀ i (hi : i < sch.order.length), i < j → (d sch.order[i]).accept = true →
      (mainEndM sch ω (prefixAccM sch ω d st0 i) sch.order[i]).spatialAlarm = false)
    (hre : ∀ i (hi : i < sch.order.length), i < j → (d sch.order[i]).accept = false →
      (d sch.order[i]).retry ≠ none) :
    ∀ i ≤ j, i ≤ sch.order.length → SwInv sch st0 τ τ' hz i (prefixAccM sch ω d st0 i) := by
  intro i
  induction i with
  | zero =>
    intro _ _ v
    change SwSite P H s (st0.site v) (τ v) (τ' v) (hz v) _ _ (st0.site v) 1
    by_cases hk : (st0.site v).kind = .terminal
    · exact .old hk 1
    · exact .fresh hk (fun i _ hi => absurd hi (by omega)) (st0.site v).pending id
  | succ i ih =>
    intro hij hi
    rw [prefixAccM_succ sch ω d st0 i hi]
    exact (swInv_tileStepM sch ω st0 τ τ' hz hV hT _ i hi (ih (by omega) (by omega)) _
      (hal i hi hij) (hre i hi hij)).2

/-- **Metric data for the cut decisions.** `d'` is any choice of decisions: only its alarm clause
depends on them. -/
theorem metricSweep_cut {d' : ∀ k, TileDecision sch k} {B N : ℕ}
    (h : MetricSweep sch ω d' st0 B N)
    (hal : ∀ i (hi : i < sch.order.length), i < j → (d sch.order[i]).accept = true →
      (mainEndM sch ω (prefixAccM sch ω d st0 i) sch.order[i]).spatialAlarm = false) :
    MetricSweep sch ω (cutDec d j) st0 B N where
  hs := h.hs
  num := h.num
  small := h.small
  cap := h.cap
  overlap := h.overlap
  nodup := h.nodup
  cover := h.cover
  alarm := fun i hi ha => by
    rcases Nat.lt_or_ge i j with hij | hij
    · rw [cutDec_lt hi hij] at ha
      rw [prefixAccM_cut i hij.le hi.le]
      exact hal i hi hij ha
    · rw [cutDec_ge h.nodup hi hij] at ha; cases ha

/-- **Step data from a sound decision and the site invariant at its position.** -/
theorem stepData_of_inv {K : RowConst} {R : RunConst} {R₀ Rv η : ℝ} (hL : 3 ≤ H.L)
    (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' hz)
    (hA : 1 ≤ sch.A_pass) (hg : max R.g (R.W₀ / R.m) ≤ sch.A_pass)
    (hcs : CoordSmall P H η) (hrm : SweepRoomSmall P H R₀ Rv) (h0 : StageSites P H s R₀ η st0)
    (hF : ∀ k, TrialFits K R (sch.cfg k) sch.A_pass Rv η)
    (hF' : ∀ k, TrialFits K R (sch.retryCfg k) sch.A_pass Rv η)
    {i : ℕ} (hi : i < sch.order.length) {acc : SweepAccM H.L sch.nT}
    (hI : SwInv sch st0 τ τ' hz i acc) {dk : TileDecision sch sch.order[i]}
    (hS : GapLoc.TileSound sch ω acc sch.order[i] dk)
    (hE : EntryOK K R (H.clock s) acc.st acc.mass) :
    StepData sch ω K R acc sch.order[i] dk := by
  have hsl : ∀ v ∈ (sch.cfg sch.order[i]).slotList, TodoAt sch i v := fun v hv =>
    (todoAt_slot hV hi (List.mem_toFinset.mpr hv)).1
  have hES := entrySites_of_swInv (sch.cfg sch.order[i]) sch hcs (hF _).conv2 hrm h0 hT.entry hI hsl
    (sch.signOf acc.st) (fun v => hT.sign_rule _ v)
  unfold StepData
  split_ifs with ha
  · exact trialData_of_outer hL hA hg hcs (hF _) hE hES (hS.accept_outer ha)
  · have ha' : dk.accept = false := by simpa using ha
    split
    · rename_i ω' hr
      refine trialData_of_outer hL hA hg hcs (hF' _) (hE.markPending _) ?_
        (hS.retry_outer ha' ω' hr)
      refine entrySites_retry hES _ (fun v => hT.sign_rule _ v) (fun v => hT.sign_rule _ v)
        fun v hv => ?_
      have h1 : v ∈ (sch.retryCfg sch.order[i]).Q_tile := List.mem_toFinset.mpr hv
      rw [hV.retry_slots] at h1
      exact List.mem_toFinset.mp h1
    · trivial

end Cut

section Concrete

variable {CD : ℝ} {hCD : 0 ≤ CD}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool)
  (s : Fin H.m) (ω : FullOmega H.L H.m PrivCoord PrivVal)
  (d : ∀ k, TileDecision (sched F A_pass signOf s) k) (st0 : GlobalStageState H.L)

/-- **`RunInputs` for the decisions before position `j`**, together with the site invariant at `j`, the
unchanged accumulators and the metric data. Every hypothesis on the run concerns positions `i < j`. -/
theorem runInputs_cut {hC : 0 ≤ schedC I.B} {hA0 : 0 ≤ A_pass} {hCsp : 0 ≤ P.C_sp}
    {R₀ Rv η : ℝ} {B N j : ℕ} {τ τ' hz : Torus3D H.L → Bool} {ηs : Torus3D H.L → Bool}
    (hS : RowSmall (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val))
    (ht : H.clock s.val ≤ schedTstar I.B) (hA : 1 ≤ A_pass)
    (hAg : (1 + (P.C_r + P.C_r / P.c_A)) / min P.c_A 1 ≤ A_pass)
    (hAw : (2 * P.C_sp + 1) / min P.c_A 1 ≤ A_pass)
    (hlam : H.lam ≤ 1) (hhalf : 4 * H.lam * (P.C_r + 1) ≤ 1)
    (hD : 2 * H.lam + 2 * cShift P (P.C_A + 3) * Real.sqrt (H.clock s.val) ≤ CD)
    (hcs : CoordSmall P H η) (hrm : SweepRoomSmall P H R₀ Rv)
    (hsm : ∀ k aux, TileSmall (I.cfg s k aux) A_pass (P.C_A + 3) ∧ ConvSmall (I.cfg s k aux) Rv η ∧
      ConvSmall (I.cfg s k aux) Rv (2 * η))
    (hleg : LegalStageBoundary P H ηs st0) (hst : st0.stage = s.val)
    (h0 : StageSites P H s.val R₀ η st0)
    (hT : SweepTruth (sched F A_pass signOf s) ω st0 τ τ' hz)
    (hre : ∀ i (hi : i < (sched F A_pass signOf s).order.length), i < j →
      (d (sched F A_pass signOf s).order[i]).accept = false →
        (d (sched F A_pass signOf s).order[i]).retry ≠ none)
    (hSound : ∀ i (hi : i < (sched F A_pass signOf s).order.length), i < j →
      GapLoc.TileSound (sched F A_pass signOf s) ω (prefixAccM (sched F A_pass signOf s) ω d st0 i)
        (sched F A_pass signOf s).order[i] (d (sched F A_pass signOf s).order[i]))
    {d' : ∀ k, TileDecision (sched F A_pass signOf s) k}
    (hM : MetricSweep (sched F A_pass signOf s) ω d' st0 B N) :
    RunInputs (sched F A_pass signOf s) ω (cutDec d j) st0
        (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val))
        (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val))
        4096 (rowRd (H.clock s.val)) (3 / 4 * H.clock s.val ^ (1 + Freedman.deltaPar)) P.C_sp ∧
      (∀ i ≤ j, i ≤ (sched F A_pass signOf s).order.length →
        prefixAccM (sched F A_pass signOf s) ω (cutDec d j) st0 i =
          prefixAccM (sched F A_pass signOf s) ω d st0 i) ∧
      (∀ i ≤ j, i ≤ (sched F A_pass signOf s).order.length →
        SwInv (sched F A_pass signOf s) st0 τ τ' hz i
          (prefixAccM (sched F A_pass signOf s) ω d st0 i)) ∧
      MetricSweep (sched F A_pass signOf s) ω (cutDec d j) st0 B N := by
  have hV := sched_valid F A_pass signOf s
  have hal : ∀ i (hi : i < (sched F A_pass signOf s).order.length), i < j →
      (d (sched F A_pass signOf s).order[i]).accept = true →
        (mainEndM (sched F A_pass signOf s) ω (prefixAccM (sched F A_pass signOf s) ω d st0 i)
          (sched F A_pass signOf s).order[i]).spatialAlarm = false :=
    fun i hi hij ha => ((hSound i hi hij).accept_outer ha).no_alarm
  have hSw := swInv_before (j := j) hV hT hal hre
  have hMc := metricSweep_cut (d := d) (j := j) hM hal
  refine ⟨?_, prefixAccM_cut, hSw, hMc⟩
  have hst_t : st0.t = H.clock s.val := by rw [hleg.t_eq, hst]
  have hclose := rowR_close _ CH_nn hCsp (clkOf H s.val) hS.η
  have hL := side_large s.isLt.le hS
  have hAp : max (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val)).g
      ((rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val)).W₀ /
        (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val)).m) ≤
        (sched F A_pass signOf s).A_pass := max_le (hS.green.trans hAg) (hS.pass.trans hAw)
  have hfit : ∀ k aux, TrialFits (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0)
      (clkOf H s.val)) (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp
      (clkOf H s.val)) (I.cfg s k aux) A_pass Rv η := fun k aux =>
    trialFits_sched A_pass s hlam hhalf hD hS k aux (hsm k aux).1 (hsm k aux).2.1 (hsm k aux).2.2
  have hpos : 0 < (sched F A_pass signOf s).order.length := by
    obtain ⟨k, -⟩ := hV.slots_cover 0
    exact List.length_pos_of_mem (hV.order_mem k)
  exact
    { clock := rfl
      hL := hL
      st_t := hst_t
      site := siteOK_start hcs.eta hlam h0 (fun i hi => by
        rw [← hst_t]; exact hleg.stored_prec i hi) hS
      reset := hleg.exact_reset
      fourth := fun i => by rw [← hst_t]; exact hleg.fourth_cap i
      spatial := hleg.spatial_decay
      data := fun i hi hE => by
        rcases Nat.lt_or_ge i j with hij | hij
        · rw [prefixAccM_cut i hij.le hi.le] at hE ⊢
          rw [cutDec_lt hi hij]
          exact stepData_of_inv (by omega) hV hT hA hAp hcs hrm h0 (fun k => hfit k false)
            (fun k => hfit k true) hi (hSw i hij.le hi.le) (hSound i hi hij) hE
        · rw [cutDec_ge hV.order_nodup hi hij]
          exact trivial
      overlap := sched_runOverlap F A_pass signOf s (cutDec d j) ht
      sep := sched_runSep F A_pass signOf s ω (cutDec d j) st0
      metric := metric_sweepRun hMc hpos
      hAout := le_rfl
      hg := le_rfl
      lag_small := hclose.1
      fourth_small := hclose.2.1
      pair_small := hclose.2.2 }

end Concrete

end

end Anderson3D.GapALegal
