import Anderson3D.GapALegalRowPrefix
import Anderson3D.GapALegalRowFree
import Anderson3D.GapAPreSweep
import Anderson3D.GapASchedEdits
import Anderson3D.GapLocIface

/-!
# Part A, O3: the row decomposition for sound decisions and the concrete schedule

* `stepData_of_sound`: at every position a sound decision (`TileSound`) whose trial is committed gives
  `StepData`. The entry coordinates come from the start of the stage (`GapAPre.StageSites`).
* `sched_runOverlap`, `sched_runSep`: overlap and separation of the tiles of the schedule `sched`.
* `runInputs_sched`: the inputs of the sweep from the entering stage state, sound decisions, the
  metric condition after the sweep and smallness.
-/

namespace Anderson3D.GapALegal

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.Multiscale
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- The row constants fit a tile: its cascade range is tested, its size and diameter are below the
caps, and `λ` and the clock are small against the constants. -/
structure TrialFits {s l : ℕ} (K : RowConst) (R : RunConst) (T : TileConfig P H s l)
    (A_pass Rv η : ℝ) : Prop where
  test : T.K_0 ⊆ T.Q_test
  card : (T.K_0.card : ℝ) ≤ K.N
  diam : ∀ a ∈ T.K_0, ∀ b ∈ T.K_0, dR a b ≤ K.Δ
  small : TileSmall T A_pass (P.C_A + 3)
  fits : RunFits K R T (P.C_A + 3)
  conv : ConvSmall T Rv η
  conv2 : ConvSmall T Rv (2 * η)

section Sound

variable {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s} {ω : Ω} {d : ∀ k, TileDecision sch k}
  {st0 : GlobalStageState H.L} {τ τ' hz : Torus3D H.L → Bool}

/-- Trial data from the outer bounds and the entry coordinates. -/
theorem trialData_of_outer {l : ℕ} {T : TileConfig P H s l} {K : RowConst} {R : RunConst}
    {A_pass Rv η : ℝ} {st : GlobalStageState H.L} {mass : Torus3D H.L → ℝ}
    {σ₀ : Torus3D H.L → Bool} {ω' : TileOmega P H T} (hL : 3 ≤ H.L) (hA : 1 ≤ A_pass)
    (hg : max R.g (R.W₀ / R.m) ≤ A_pass) (hcs : CoordSmall P H η) (hF : TrialFits K R T A_pass Rv η)
    (hE : EntryOK K R T.t st mass) (hS : EntrySites T Rv η (P.C_A + 2) σ₀ st mass)
    (hout : GapLoc.OuterBound T A_pass fun k => runTileFreeM T st mass σ₀ A_pass k ω') :
    TrialData K R T st mass σ₀ A_pass ω' := by
  have hCA := C_A_pos P
  have hent := entryCoord_init (by linarith) hF.conv hS
  rw [show P.C_A + 2 + 1 = P.C_A + 3 by ring] at hent
  exact ⟨hout, exitOK_of_outer hL hE hA hg (by linarith) hcs hF.small hent hF.fits hout, hF.test,
    hF.card, hF.diam⟩

/-- **Step data from a sound decision.** -/
theorem stepData_of_sound {K : RowConst} {R : RunConst} {R₀ Rv η : ℝ} (hL : 3 ≤ H.L)
    (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' hz)
    (hC : TrialsCommitted sch ω d st0) (hA : 1 ≤ sch.A_pass) (hg : max R.g (R.W₀ / R.m) ≤ sch.A_pass)
    (hcs : CoordSmall P H η) (hrm : SweepRoomSmall P H R₀ Rv) (h0 : StageSites P H s R₀ η st0)
    (hF : ∀ k, TrialFits K R (sch.cfg k) sch.A_pass Rv η)
    (hF' : ∀ k, TrialFits K R (sch.retryCfg k) sch.A_pass Rv η)
    (j : ℕ) (hj : j < sch.order.length)
    (hS : GapLoc.TileSound sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j]))
    (hE : EntryOK K R (H.clock s) (prefixAccM sch ω d st0 j).st (prefixAccM sch ω d st0 j).mass) :
    StepData sch ω K R (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j]) := by
  have hI := swInv_prefixAccM sch ω d st0 τ τ' hz hV hT hC j hj.le
  have hsl : ∀ v ∈ (sch.cfg sch.order[j]).slotList, TodoAt sch j v := fun v hv =>
    (todoAt_slot hV hj (List.mem_toFinset.mpr hv)).1
  have hES := entrySites_of_swInv (sch.cfg sch.order[j]) sch hcs (hF _).conv2 hrm h0 hT.entry hI hsl
    (sch.signOf (prefixAccM sch ω d st0 j).st) (fun v => hT.sign_rule _ v)
  unfold StepData
  split_ifs with ha
  · exact trialData_of_outer hL hA hg hcs (hF _) hE hES (hS.accept_outer ha)
  · have ha' : (d sch.order[j]).accept = false := by simpa using ha
    split
    · rename_i ω' hr
      refine trialData_of_outer hL hA hg hcs (hF' _) (hE.markPending _) ?_
        (hS.retry_outer ha' ω' hr)
      refine entrySites_retry hES _ (fun v => hT.sign_rule _ v) (fun v => hT.sign_rule _ v)
        fun v hv => ?_
      have h1 : v ∈ (sch.retryCfg sch.order[j]).Q_tile := List.mem_toFinset.mpr hv
      rw [hV.retry_slots] at h1
      exact List.mem_toFinset.mp h1
    · trivial

end Sound

section Concrete

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool)
  (s : Fin H.m) (ω : FullOmega H.L H.m PrivCoord PrivVal)
  (d : ∀ k, TileDecision (sched F A_pass signOf s) k) (st0 : GlobalStageState H.L)

lemma runTest_sub_ordTest (j : ℕ) : runTest (sched F A_pass signOf s) d j ⊆
    ordTest I s (runAux F A_pass signOf s d) j := by
  by_cases h : j < (sched F A_pass signOf s).order.length
  · rw [runTest, dite_eq_left h, ordTest,
      dite_eq_left (show j < (colourOrder (I.color s)).length from h), runAux, dite_eq_left h]
    unfold stepTest
    cases ha : (d (sched F A_pass signOf s).order[j]).accept with
    | true => exact Finset.Subset.refl _
    | false =>
      cases (d (sched F A_pass signOf s).order[j]).retry with
      | none => exact Finset.empty_subset _
      | some ω' => exact Finset.Subset.refl _
  · rw [runTest, dite_eq_right h]; exact Finset.empty_subset _

/-- **Overlap of the tested regions along the run.** -/
theorem sched_runOverlap (ht : H.clock s.val ≤ schedTstar I.B) (i : Torus3D H.L) :
    ((Finset.range (sched F A_pass signOf s).order.length).filter fun j =>
      i ∈ runTest (sched F A_pass signOf s) d j).card ≤ 4096 :=
  (Finset.card_le_card fun j hj => by
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, runTest_sub_ordTest F A_pass signOf s d j hj.2⟩).trans
      (sched_order_overlap I s ht (runAux F A_pass signOf s d) i)

/-- **Separation of the edits from untested rows along the run.** -/
theorem sched_runSep : ∀ j < (sched F A_pass signOf s).order.length, ∀ i,
    i ∉ runTest (sched F A_pass signOf s) d j →
      ∀ a ∈ runEdit (sched F A_pass signOf s) ω d st0 j,
        Nat.ceil ((H.clock s.val) ^ (-5 : ℝ)) ≤ ResetGeom.torusL1Dist H.L i a := by
  intro j hj i hi a ha
  refine sched_run_sep F A_pass signOf s ω d st0 j hj i (fun h => hi ?_) a ha
  rw [runEdit, dite_eq_left hj] at ha
  rw [ordTest, dite_eq_left (show j < (colourOrder (I.color s)).length from hj), runAux,
    dite_eq_left hj] at h
  rw [runTest, dite_eq_left hj]
  unfold stepTest
  unfold stepEdits at ha
  revert h ha
  cases (d (sched F A_pass signOf s).order[j]).accept with
  | true => exact fun _ h => h
  | false =>
    cases (d (sched F A_pass signOf s).order[j]).retry with
    | none => exact fun ha => absurd ha (Finset.notMem_empty _)
    | some ω' => exact fun _ h => h

end Concrete

end

end Anderson3D.GapALegal
