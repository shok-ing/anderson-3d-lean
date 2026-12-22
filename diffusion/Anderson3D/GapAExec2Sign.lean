import Anderson3D.GapAExec2Entry
import Anderson3D.GapLocReport
import Anderson3D.GapASchedSweep

/-!
# Part A: the saved sign

`stageSign st v := decide (0 < (st.site v).a)`: the saved sign of a sweep, a function of the field
`a` of the record of `v`.

* `stageSign_congr`, `stageSign_record`: it reads the record of `v` only.
* `stageSign_markPending`, `stageSign_rollbackM`: marking sites pending does not change it (at any site).
* `stageSign_entry`: at a coupled site carrying its planned report it is `planSign ω s`.
* `stageSign_prefix`: during the sweep, a coupled site not yet visited has the sign `planSign ω s`, a
  visited one `planSign ω (s + 1)`.
* `stageSign_next`: `xor` with the next flip of a tile seed gives the report of stage `s + 1`;
  `signOK_stageSign`: the hypothesis `GapLoc.SignOK`.
* `seedReads_sched`: the seeds of the concrete schedule read the flips of the full sample.
-/

namespace Anderson3D.GapA.Exec

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapAProb Anderson3D.GapLoc
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- **The saved sign**: the sign of the stored field `a`. -/
def stageSign {L : ℕ} [NeZero L] (st : GlobalStageState L) (v : Torus3D L) : Bool :=
  decide (0 < (st.site v).a)

/-! ## 1. Locality and rollback -/

lemma stageSign_congr {L : ℕ} [NeZero L] {st st' : GlobalStageState L} {v : Torus3D L}
    (h : (st.site v).a = (st'.site v).a) : stageSign st v = stageSign st' v := by
  unfold stageSign; rw [h]

/-- It reads only the record of `v` (`SignOK.loc`). -/
lemma stageSign_record {L : ℕ} [NeZero L] (st st' : GlobalStageState L) (v : Torus3D L)
    (h : st.site v = st'.site v) : stageSign st v = stageSign st' v := stageSign_congr (by rw [h])

/-- **Marking sites pending does not change the saved signs.** -/
theorem stageSign_markPending {L : ℕ} [NeZero L] (st : GlobalStageState L) (S : Finset (Torus3D L))
    (v : Torus3D L) : stageSign (markPending st S) v = stageSign st v := by
  refine stageSign_congr ?_
  unfold markPending
  dsimp only
  split_ifs <;> rfl

/-- **After the rollback of a failed tile the saved signs are the old ones**, at every site. -/
theorem stageSign_rollbackM {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s)
    (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT) (v : Torus3D H.L) :
    stageSign (rollbackM sch acc k) v = stageSign acc.st v := stageSign_markPending _ _ v

/-! ## 2. Planned signs -/

section Plan

variable {PrivCoord : Type} {PrivVal : PrivCoord → Type} {s l : ℕ}
  {ω : FullOmega H.L H.m PrivCoord PrivVal}

/-- At a site carrying the stage-`s` report, the saved sign is the planned one. -/
theorem stageSign_entry {st : GlobalStageState H.L} {v : Torus3D H.L}
    (h : (st.site v).a = stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω v)
      (fun i => fullOmegaFlips ω (v, i)) s) : stageSign st v = planSign ω s v := by
  unfold stageSign; rw [h]; exact decide_stageReportAt P H ω v s

/-- **Saved sign and next flip give the report of stage `s + 1`.** -/
theorem stageSign_next {T : TileConfig P H s l} {ω' : TileOmega P H T} (hr : SeedReads T ω ω')
    {st : GlobalStageState H.L} {v : Torus3D H.L} (hv : v ∈ T.U_phys)
    (h : (st.site v).a = stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω v)
      (fun i => fullOmegaFlips ω (v, i)) s) :
    xor (stageSign st v) (omegaNextFlip T ω' v) = planSign ω (s + 1) v ∧
    Anderson3D.signVal (xor (stageSign st v) (omegaNextFlip T ω' v)) *
        Replay.reportMag P.σ P.q H.m (s + 1) =
      stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω v) (fun i => fullOmegaFlips ω (v, i)) (s + 1) := by
  have h1 : xor (stageSign st v) (omegaNextFlip T ω' v) = planSign ω (s + 1) v := by
    rw [stageSign_entry h, hr.next hv, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  exact ⟨h1, by rw [h1, stageReportAt_eq_planSign P H ω v (Nat.succ_ne_zero s)]⟩

/-- **Saved sign and all later flips give the horizon sign.** -/
theorem stageSign_final {T : TileConfig P H s l} {ω' : TileOmega P H T} (hr : SeedReads T ω ω')
    {st : GlobalStageState H.L} {v : Torus3D H.L} (hv : v ∈ T.U_phys)
    (h : (st.site v).a = stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω v)
      (fun i => fullOmegaFlips ω (v, i)) s) :
    omegaFinalSign T (stageSign st) ω' v = fullOmegaTrueSign ω v :=
  hr.final_true hv (stageSign_entry h)

/-- **`GapLoc.SignOK` for the saved sign**, with the planned reports of stage `s + 1`. -/
theorem signOK_stageSign (sch : SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s)
    (hsg : sch.signOf = stageSign) (hseed : ∀ k, SeedReads (sch.cfg k) ω (sch.seed k ω))
    (hU : ∀ k, (sch.cfg k).Q_tile ⊆ (sch.cfg k).U_phys) {st0 : GlobalStageState H.L}
    (hsign : ∀ v, (st0.site v).kind = .coupled → (st0.site v).a =
      stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω v) (fun i => fullOmegaFlips ω (v, i)) s) :
    SignOK sch ω st0 fun v =>
      stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω v) (fun i => fullOmegaFlips ω (v, i)) (s + 1) where
  loc := fun st st' v h => by rw [hsg]; exact stageSign_record st st' v h
  next := fun k v hv hk _ => by rw [hsg]; exact (stageSign_next (hseed k) (hU k hv) (hsign v hk)).2

/-- **The saved signs along the run are the planned ones.** -/
theorem stageSign_prefix {sch : SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s}
    {st0 : GlobalStageState H.L} {d : ∀ k, TileDecision sch k} {η : Torus3D H.L → Bool}
    (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 (planSign ω s) (planSign ω (s + 1)) η)
    (hC : TrialsCommitted sch ω d st0) (j : ℕ) (hj : j ≤ sch.order.length) (v : Torus3D H.L)
    (hk : ((prefixAccM sch ω d st0 j).st.site v).kind = .coupled) :
    (TodoAt sch j v → stageSign (prefixAccM sch ω d st0 j).st v = planSign ω s v) ∧
      (¬ TodoAt sch j v → stageSign (prefixAccM sch ω d st0 j).st v = planSign ω (s + 1) v) := by
  have h := swInv_prefixAccM sch ω d st0 _ _ η hV hT hC j hj v
  unfold stageSign
  generalize (prefixAccM sch ω d st0 j).st.site v = sd at h hk ⊢
  generalize (prefixAccM sch ω d st0 j).mass v = m at h
  cases h with
  | old hk' m => rw [hk'] at hk; cases hk
  | fresh hk' ht p hp => exact ⟨fun _ => hT.entry v hk, fun h => absurd ht h⟩
  | coup hk' ht p hl =>
    refine ⟨fun h => absurd h ht, fun _ => ?_⟩
    have hx : xor (planSign ω s v) (xor (planSign ω s v) (planSign ω (s + 1) v)) =
        planSign ω (s + 1) v := by
      rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    change decide (0 < Anderson3D.signVal
      (xor (planSign ω s v) (xor (planSign ω s v) (planSign ω (s + 1) v))) * _) = _
    rw [hx]; exact decide_signVal _ (reportMag_pos P H (by omega))
  | aux hk' ht ξ p hp =>
    change (auxUpd P (H.clock s) (preconvertSite (H.clock s) (st0.site v)) ξ).kind = _ at hk
    rw [auxUpd_kind hk'] at hk; cases hk
  | term hk' sd h1 h3 m => rw [h1] at hk; cases hk

end Plan

/-! ## 3. The concrete schedule -/

section Sched

open Anderson3D.GapA.Sched

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}

lemma seedReads_fullEmb {s l : ℕ} {T : TileConfig P H s l}
    (S : TileSeedEmbedding P H PrivCoord PrivVal P_priv T) (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    SeedReads T ω ((fullEmb S).pull ω) := by
  cases s with
  | zero => exact seedReads_toFull0 S ω
  | succ s => exact seedReads_toFull S (Nat.succ_pos s) ω

variable {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L} (F : SeedFam P_priv I pSite) (A_pass : ℝ)

/-- **The seeds of the schedule read the flips of the full sample.** -/
theorem seedReads_sched (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (k : Fin (sched F A_pass signOf s).nT) :
    SeedReads ((sched F A_pass signOf s).cfg k) ω ((sched F A_pass signOf s).seed k ω) :=
  seedReads_fullEmb (F.S s k) ω

/-- The slots of a tile of the schedule are among its physical sites. -/
lemma sched_tile_sub_phys (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
    (k : Fin (sched F A_pass signOf s).nT) :
    ((sched F A_pass signOf s).cfg k).Q_tile ⊆ ((sched F A_pass signOf s).cfg k).U_phys := by
  intro x hx
  change x ∈ (I.cfg s k false).K_0
  exact (I.mem_K0_iff s k false x).2 ⟨x, hx, by
    rw [linf_self]; exact Nat.zero_le _⟩

/-- **`SignOK` for the concrete schedule with the saved sign `stageSign`.** -/
theorem signOK_sched (s : Fin H.m) (ω : FullOmega H.L H.m PrivCoord PrivVal)
    {st0 : GlobalStageState H.L}
    (hsign : ∀ v, (st0.site v).kind = .coupled → (st0.site v).a =
      stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω v) (fun i => fullOmegaFlips ω (v, i)) s) :
    SignOK (sched F A_pass stageSign s) ω st0 fun v =>
      stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω v) (fun i => fullOmegaFlips ω (v, i)) (s + 1) :=
  signOK_stageSign _ rfl (seedReads_sched F A_pass stageSign s ω)
    (sched_tile_sub_phys F A_pass stageSign s) hsign

end Sched

end

end Anderson3D.GapA.Exec
