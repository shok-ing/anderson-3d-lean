import Anderson3D.GapAExec2Legal
import Anderson3D.GapLocSweep
import Anderson3D.GapAPrePending
import Anderson3D.MasterRepair3Stored

/-!
# Part A: the family clauses after the sweep and the first reset

* `sweepEndM_congr`: two entering states with the same stored records and the same decisions have the
  same stored records at the sweep end.
* `sweepEnd_clock`, `sweepEnd_report`: at the sweep end every active site is at clock index `s + 1`,
  and a coupled site carries its planned report.
* `famRegular_execNextM`, `execSweepStateM_active_const`, `famAuxPending_execNextM`: the clauses of
  `FamRegular` at `s + 1`, constancy of the active set on cells, and `FamAuxPending`.

The inputs on constancy are that the decisions and the stored vector of the data are constant on the
cells of the new cuts (`DataConst`).
-/

namespace Anderson3D.GapA.Exec

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset
open Anderson3D.Multiscale Anderson3D.GapLoc
open Anderson3D.Multiscale.MasterRepair3 (FamRegular FamAuxPending)
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. Stored records of the sweep end -/

/-- The retry stays in the tested region of its tile. -/
def RetryCascade {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) : Prop :=
  ∀ k, ∀ x ∈ (sch.retryCfg k).Q_tile, ∀ z : Torus3D H.L,
    ResetGeom.torusLinfDist H.L x z ≤ ((sch.retryCfg k).B_cap + 1) * (sch.retryCfg k).R0 →
      z ∈ (sch.cfg k).Q_test

section Congr

variable {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s}

lemma boxOK_univ (hV : SweepScheduleValid sch) (hr : RetryCascade sch) (k : Fin sch.nT) :
    BoxOK sch k Finset.univ where
  main := fun _ _ z _ => Finset.mem_univ z
  retry := fun _ _ z _ => Finset.mem_univ z
  test := Finset.subset_univ _
  casc := hV.cascade_test k
  casc' := hr k

/-- **The stored records at the sweep end are a function of the entering ones and the decisions.** -/
theorem sweepEndM_congr (hV : SweepScheduleValid sch) (hr : RetryCascade sch)
    (hrule : ∀ st v, sch.signOf st v = decide (0 < (st.site v).a)) (ω : Ω)
    (d : ∀ k, TileDecision sch k) {st st' : GlobalStageState H.L}
    (h : ∀ i, eraseExact (st.site i) = eraseExact (st'.site i)) (i : Torus3D H.L) :
    eraseExact ((sweepEndM sch ω d st).site i) = eraseExact ((sweepEndM sch ω d st').site i) := by
  have key : ∀ j ≤ sch.order.length, ∃ r : Torus3D H.L → SRec,
      StoredEq sch (prefixAccM sch ω d st j) r ∧ StoredEq sch (prefixAccM sch ω d st' j) r := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun i => ⟨eraseExact (st.site i), 1, false⟩, storedEq_init sch st, ?_⟩
      have h0 : (fun i => (⟨eraseExact (st.site i), 1, false⟩ : SRec)) =
          fun i => ⟨eraseExact (st'.site i), 1, false⟩ := funext fun i => by rw [h i]
      rw [h0]; exact storedEq_init sch st'
    | succ j ih =>
      intro hj
      obtain ⟨r, h1, h2⟩ := ih (by omega)
      rw [prefixAccM_succ sch ω d st j hj, prefixAccM_succ sch ω d st' j hj]
      exact ⟨_, storedEq_tileStep (sg := fun a => decide (0 < a)) hrule (boxOK_univ hV hr _) 0 ω h1 _,
        storedEq_tileStep (sg := fun a => decide (0 < a)) hrule (boxOK_univ hV hr _) 0 ω h2 _⟩
  obtain ⟨r, h1, h2⟩ := key _ le_rfl
  rw [sweepEndM_stored ω d st h1 i, sweepEndM_stored ω d st' h2 i]

/-! ## 2. Clock index and report at the sweep end -/

variable {ω : Ω} {d : ∀ k, TileDecision sch k} {st0 : GlobalStageState H.L}
  {τ τ' η : Torus3D H.L → Bool}

/-- **Record of a survivor at the sweep end.** -/
theorem sweepEnd_site (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' η)
    (hC : TrialsCommitted sch ω d st0) (v : Torus3D H.L)
    (hk : ((sweepEndM sch ω d st0).site v).kind ≠ .terminal) :
    (st0.site v).kind ≠ .terminal ∧
    (((st0.site v).kind = .coupled ∧ ∃ p, (sweepEndM sch ω d st0).site v =
        withP (coupUpd P H s (st0.site v) (τ v) (xor (τ v) (τ' v))) p) ∨
      ∃ ξ p, (sweepEndM sch ω d st0).site v =
        withP (auxUpd P (H.clock s) (preconvertSite (H.clock s) (st0.site v)) ξ) p) := by
  have h := swInv_prefixAccM sch ω d st0 τ τ' η hV hT hC _ le_rfl v
  rw [prefixAccM_length] at h
  obtain ⟨p, hp⟩ : ∃ p, (sweepEndM sch ω d st0).site v =
      withP ((sweepRunM sch ω d st0).st.site v) p := by
    change ∃ p, (markPending (sweepRunM sch ω d st0).st (sweepRunM sch ω d st0).guards).site v = _
    unfold markPending
    dsimp only
    split_ifs
    · exact ⟨true, rfl⟩
    · exact ⟨_, (withP_self _).symm⟩
  rw [hp] at hk ⊢
  change ((sweepRunM sch ω d st0).st.site v).kind ≠ _ at hk
  generalize (sweepRunM sch ω d st0).st.site v = sd at h hk ⊢
  generalize (sweepRunM sch ω d st0).mass v = m at h
  cases h with
  | old hk' m => exact absurd hk' hk
  | fresh hk' ht p' hp' => exact absurd ht (not_todoAt_end hV v)
  | coup hk' ht p' hl => exact ⟨by rw [hk']; exact fun h => (by cases h), Or.inl ⟨hk', p, rfl⟩⟩
  | aux hk' ht ξ p' hp' => exact ⟨hk', Or.inr ⟨ξ, p, rfl⟩⟩
  | term hk' sd h1 h3 m => exact absurd h1 hk

/-- **Every survivor has been advanced once.** -/
theorem sweepEnd_clock (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' η)
    (hC : TrialsCommitted sch ω d st0)
    (h0 : ∀ v ∈ st0.activeSet, (st0.site v).clockIdx = s) (v : Torus3D H.L)
    (hk : ((sweepEndM sch ω d st0).site v).kind ≠ .terminal) :
    ((sweepEndM sch ω d st0).site v).clockIdx = s + 1 := by
  obtain ⟨hn, ⟨_, p, hp⟩ | ⟨ξ, p, hp⟩⟩ := sweepEnd_site hV hT hC v hk
  · rw [hp]; rfl
  · rw [hp]
    change (preconvertSite (H.clock s) (st0.site v)).clockIdx + 1 = s + 1
    rw [← h0 v (mem_active_of_ne hn)]
    unfold preconvertSite; split_ifs <;> rfl

/-- **A coupled survivor carries the report with the sign `τ'`.** -/
theorem sweepEnd_report (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' η)
    (hC : TrialsCommitted sch ω d st0) (v : Torus3D H.L)
    (hk : ((sweepEndM sch ω d st0).site v).kind = .coupled) :
    ((sweepEndM sch ω d st0).site v).a =
      Anderson3D.signVal (τ' v) * Replay.reportMag P.σ P.q H.m (s + 1) := by
  obtain ⟨hn, ⟨_, p, hp⟩ | ⟨ξ, p, hp⟩⟩ := sweepEnd_site hV hT hC v (by rw [hk]; exact fun h => by cases h)
  · rw [hp]
    have hx : xor (τ v) (xor (τ v) (τ' v)) = τ' v := by cases τ v <;> cases τ' v <;> rfl
    change Anderson3D.signVal (xor (τ v) (xor (τ v) (τ' v))) * _ = _
    rw [hx]
  · rw [hp] at hk
    change (auxUpd P (H.clock s) (preconvertSite (H.clock s) (st0.site v)) ξ).kind = _ at hk
    rw [auxUpd_kind hn] at hk; cases hk

end Congr

/-! ## 3. Family clauses of the post-reset family -/

section Family

variable {PrivCoord : Type} {PrivVal : PrivCoord → Type} (D : ExecDataM P H PrivCoord PrivVal)
  (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (st_in : ℝ → GlobalStageState H.L)
  (prevCuts : Finset ℝ)

/-- **Decisions and stored values are constant on the cells of the new cuts.** -/
structure DataConst : Prop where
  dec : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v,
    Replay.sameCell (execCutsM D ω s st_in prevCuts) E₁ E₂ → D.dec ω s st_in E₁ = D.dec ω s st_in E₂
  stored : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v,
    Replay.sameCell (execCutsM D ω s st_in prevCuts) E₁ E₂ → ∀ x,
      D.stored ω s st_in E₁ x = D.stored ω s st_in E₂ x

/-- Plain properties of the schedule of one stage: signs are read off the records, the seeds read the
flips of the full sample. -/
structure SchedOK : Prop where
  valid : SweepScheduleValid (D.sched s)
  casc : RetryCascade (D.sched s)
  rule : ∀ st v, (D.sched s).signOf st v = decide (0 < (st.site v).a)
  seed : ∀ k, SeedReads ((D.sched s).cfg k) ω ((D.sched s).seed k ω)

variable {D ω s st_in prevCuts}

lemma mem_execCuts_of_prev {E : ℝ} (hE : E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ)) :
    E ∉ (prevCuts : Set ℝ) := fun h => hE (execCutsM_mono D ω s st_in prevCuts h)

theorem famRegular_eraseExact {k : ℕ} {st : ℝ → GlobalStageState H.L} {cuts : Finset ℝ}
    (h : FamRegular k ω st cuts) {E₁ E₂ : ℝ} (h1 : E₁ ∈ Set.Ioo P.u P.v) (h2 : E₂ ∈ Set.Ioo P.u P.v)
    (hs : Replay.sameCell cuts E₁ E₂) (i : Torus3D H.L) :
    eraseExact ((st E₁).site i) = eraseExact ((st E₂).site i) :=
  eraseExact_eq_iff.2 ⟨h.kind_const E₁ h1 E₂ h2 hs i, h.a_const E₁ h1 E₂ h2 hs i,
    h.ell_const E₁ h1 E₂ h2 hs i, h.stored_const E₁ h1 E₂ h2 hs i, h.pending_const E₁ h1 E₂ h2 hs i,
    h.clock_const E₁ h1 E₂ h2 hs i⟩

/-- Stored records of the sweep end on cells. -/
theorem execSweepStateM_const (hO : SchedOK D ω s) (hD : DataConst D ω s st_in prevCuts)
    (hF : FamRegular s.val ω st_in prevCuts) {E₁ E₂ : ℝ} (h1 : E₁ ∈ Set.Ioo P.u P.v)
    (h2 : E₂ ∈ Set.Ioo P.u P.v) (hs : Replay.sameCell (execCutsM D ω s st_in prevCuts) E₁ E₂)
    (i : Torus3D H.L) : eraseExact ((execSweepStateM D ω s st_in E₁).site i) =
      eraseExact ((execSweepStateM D ω s st_in E₂).site i) := by
  unfold execSweepStateM
  rw [hD.dec E₁ h1 E₂ h2 hs]
  exact sweepEndM_congr hO.valid hO.casc hO.rule ω _
    (famRegular_eraseExact hF h1 h2 (GapC.sameCell_mono (execCutsM_mono D ω s st_in prevCuts) hs)) i

/-- **`active_const`**: the active set of the sweep output is constant on energy cells. -/
theorem execSweepStateM_active_const (hO : SchedOK D ω s) (hD : DataConst D ω s st_in prevCuts)
    (hF : FamRegular s.val ω st_in prevCuts) :
    ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v,
      Replay.sameCell (execCutsM D ω s st_in prevCuts) E₁ E₂ →
      (execSweepStateM D ω s st_in E₁).activeSet = (execSweepStateM D ω s st_in E₂).activeSet :=
  fun _ h1 _ h2 hs => Finset.ext fun i => mem_active_congr (execSweepStateM_const hO hD hF h1 h2 hs i)

/-- Stored records after the reset on cells. -/
theorem execNextM_const (hO : SchedOK D ω s) (hD : DataConst D ω s st_in prevCuts)
    (hF : FamRegular s.val ω st_in prevCuts) {E₁ E₂ : ℝ} (h1 : E₁ ∈ Set.Ioo P.u P.v)
    (h2 : E₂ ∈ Set.Ioo P.u P.v) (hs : Replay.sameCell (execCutsM D ω s st_in prevCuts) E₁ E₂)
    (i : Torus3D H.L) : eraseExact ((execNextM D ω s st_in E₁).site i) =
      eraseExact ((execNextM D ω s st_in E₂).site i) := by
  have hc := execSweepStateM_const hO hD hF h1 h2 hs
  let r : Torus3D H.L → SRec := fun i => ⟨(execSweepStateM D ω s st_in E₂).site i, 1, false⟩
  have e1 := updateActiveR_stored (execSweepStateM D ω s st_in E₁)
    (fun i => ((execSweepStateM D ω s st_in E₁).site i.1).rExact + execZM D ω s st_in E₁ i)
    (fun i => D.stored ω s st_in E₁ i.1) (r := r) hc (D.stored ω s st_in E₂)
    (fun i => hD.stored E₁ h1 E₂ h2 hs i.1) i
  have e2 := updateActiveR_stored (execSweepStateM D ω s st_in E₂)
    (fun i => ((execSweepStateM D ω s st_in E₂).site i.1).rExact + execZM D ω s st_in E₂ i)
    (fun i => D.stored ω s st_in E₂ i.1) (r := r) (fun _ => rfl) (D.stored ω s st_in E₂)
    (fun _ => rfl) i
  exact e1.trans e2.symm

/-- **`FamRegular` after the sweep and the first reset.** -/
theorem famRegular_execNextM (hO : SchedOK D ω s) (hD : DataConst D ω s st_in prevCuts)
    (hF : FamRegular s.val ω st_in prevCuts)
    (hT : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
      SweepTruth (D.sched s) ω (st_in E) (planSign ω s) (planSign ω (s + 1)) (fullOmegaTrueSign ω))
    (hC : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
      TrialsCommitted (D.sched s) ω (D.dec ω s st_in E) (st_in E))
    (hst : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
      ∀ i : {i // i ∈ (execSweepStateM D ω s st_in E).activeSet},
        ‖D.stored ω s st_in E i.1 - (((execSweepStateM D ω s st_in E).site i.1).rExact +
          execZM D ω s st_in E i)‖ ≤ (H.clock (s + 1)) ^ (5000 : ℕ)) :
    FamRegular (s.val + 1) ω (execNextM D ω s st_in) (execCutsM D ω s st_in prevCuts) := by
  have hc := fun E₁ h1 E₂ h2 hs i =>
    eraseExact_eq_iff.1 (execNextM_const hO hD hF (E₁ := E₁) (E₂ := E₂) h1 h2 hs i)
  refine ⟨fun E hE hn => ?_, fun E₁ h1 E₂ h2 hs i => (hc E₁ h1 E₂ h2 hs i).1,
    fun E₁ h1 E₂ h2 hs i => (hc E₁ h1 E₂ h2 hs i).2.2.2.2.1,
    fun E₁ h1 E₂ h2 hs i => (hc E₁ h1 E₂ h2 hs i).2.1,
    fun E₁ h1 E₂ h2 hs i => (hc E₁ h1 E₂ h2 hs i).2.2.1,
    fun E₁ h1 E₂ h2 hs i => (hc E₁ h1 E₂ h2 hs i).2.2.2.2.2,
    fun E₁ h1 E₂ h2 hs i => (hc E₁ h1 E₂ h2 hs i).2.2.2.1,
    fun E hE hn x hx => ?_, fun E hE hn x hx => ?_, fun E hE hn x hx => ?_⟩
  · exact (execNextWith_E D ω s st_in _ E).trans (hF.energy E hE (mem_execCuts_of_prev hn))
  · have hx' : x ∈ (execSweepStateM D ω s st_in E).activeSet := by
      simpa [GlobalStageState.activeSet, execNextM, execNextWith, updateActiveR] using hx
    have e1 : ((execNextM D ω s st_in E).site x).rStored = D.stored ω s st_in E x := dite_eq_left hx'
    have e2 : ((execNextM D ω s st_in E).site x).rExact =
        ((execSweepStateM D ω s st_in E).site x).rExact + execZM D ω s st_in E ⟨x, hx'⟩ :=
      dite_eq_left hx'
    rw [e1, e2]; exact hst E hE hn ⟨x, hx'⟩
  · have hx' : ((execNextM D ω s st_in E).site x).kind ≠ .terminal := (Finset.mem_filter.1 hx).2
    exact sweepEnd_clock hO.valid (hT E hE hn) (hC E hE hn)
      (hF.clock_eq E hE (mem_execCuts_of_prev hn)) x hx'
  · rw [stageReportAt_eq_planSign P H ω x (Nat.succ_ne_zero _)]
    exact sweepEnd_report hO.valid (hT E hE hn) (hC E hE hn) x hx

/-- **`FamAuxPending` after the sweep and the first reset.** -/
theorem famAuxPending_execNextM (hO : SchedOK D ω s) (h : FamAuxPending s.val ω st_in prevCuts) :
    FamAuxPending (s.val + 1) ω (execNextM D ω s st_in) (execCutsM D ω s st_in prevCuts) :=
  fun E hE hn => auxPending_execNextWith D ω s st_in hO.valid _ E (h E hE (mem_execCuts_of_prev hn))

end Family

end

end Anderson3D.GapA.Exec
