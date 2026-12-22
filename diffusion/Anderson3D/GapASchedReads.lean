import Anderson3D.GapASchedHist
import Anderson3D.GapCGlueBirth

/-!
# Part A, concrete schedule 7: what was read before a sweep starts

`EntryReadsOK` (the input of `histOK_run`, `sched_fail_piece_le`) on the actual run.

* `ReadsOK F n E0 st`: no slot draw of a stage `≥ n` lies in `E0`, and every flip of the unread suffix
  at stage `n` lying in `E0` belongs to a terminal or pending site of `st`.
* `readsOK_sweep`: the sweep of stage `s` (all its first trials) carries `ReadsOK` from `s` to `s + 1`.
  The next flips read at processed slots leave the suffix.
* `CommitReadsOK`, `readsOK_commit`: the same for the heat trials and the commit.  The condition is on
  the reads only: a core or contacted site is installed, kept pending, or was already closed.
* `runReads`, `readsOK_run`, `entryReadsOK_run`: induction over the stages of `repairedRun`, at every
  energy off the cuts of the run.
-/

namespace Anderson3D.GapA.Sched

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapAProb Anderson3D.GapA.Exec Anderson3D.GapC Anderson3D.GapCGlue
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. Closed sites -/

/-- Terminal or pending. -/
def Closed {L : ℕ} [NeZero L] (st : GlobalStageState L) (x : Torus3D L) : Prop :=
  x ∈ st.terminalSet ∨ x ∈ st.pendingSet

lemma closed_iff_inel {L : ℕ} [NeZero L] (st : GlobalStageState L) (x : Torus3D L) :
    Closed st x ↔ Inel st x := by
  unfold Closed Inel
  simp only [GlobalStageState.terminalSet, GlobalStageState.pendingSet, Finset.mem_filter,
    Finset.mem_univ, true_and]
  by_cases h : (st.site x).kind = .terminal <;> simp [h]

lemma closed_iff {L : ℕ} [NeZero L] (st : GlobalStageState L) (x : Torus3D L) :
    Closed st x ↔ x ∉ st.activeSet \ st.pendingSet := (closed_iff_inel st x).trans (inel_iff st x)

/-- Closed sites stay closed at the end of the sweep (guards only become pending). -/
lemma closed_sweepEndM {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω)
    (d : ∀ k, TileDecision sch k) (st0 : GlobalStageState H.L) {x : Torus3D H.L}
    (h : Closed (prefixAccM sch ω d st0 sch.order.length).st x) : Closed (sweepEndM sch ω d st0) x := by
  rw [prefixAccM_length] at h
  rw [closed_iff_inel] at h ⊢
  rcases h with h | h
  · exact Or.inl ((markPending_kind _ (sweepRunM sch ω d st0).guards x).trans h)
  · exact Or.inr (markPending_keep _ (sweepRunM sch ω d st0).guards x h)

/-- The unread suffix of stage `n + 1` is the suffix of stage `n` without its first flip. -/
lemma physCoord_succ (PrivCoord : Type) (n : ℕ) (x : Torus3D H.L) (r : Fin (H.m - (n + 1))) :
    physCoord H PrivCoord (n + 1) x r = physCoord H PrivCoord n x ⟨r.val + 1, by omega⟩ := by
  cases n with
  | zero =>
    simp only [physCoord, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and]
    omega
  | succ n =>
    simp only [physCoord, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and]
    omega

/-! ## 2. One stage -/

section Stage

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool)

/-- **Reads `E0` before stage `n`**, relative to the state `st` entering stage `n`. -/
structure ReadsOK (n : ℕ) (E0 : Finset (FullCoord H.L H.m PrivCoord)) (st : GlobalStageState H.L) :
    Prop where
  slot : ∀ s' : Fin H.m, n ≤ s'.val → ∀ k j,
    (Sum.inr (Sum.inr ((F.S s' k).slotCoord j)) : FullCoord H.L H.m PrivCoord) ∉ E0
  phys : ∀ x r, physCoord H PrivCoord n x r ∈ E0 → Closed st x

variable {F} in
theorem ReadsOK.entry {s : Fin H.m} {E0 : Finset (FullCoord H.L H.m PrivCoord)}
    {st : GlobalStageState H.L} (h : ReadsOK F s.val E0 st) : EntryReadsOK F s E0 st :=
  ⟨h.slot s le_rfl, fun x r hx => (closed_iff st x).1 (h.phys x r hx)⟩

/-- Nothing read. -/
theorem readsOK_empty (n : ℕ) (st : GlobalStageState H.L) : ReadsOK F n ∅ st :=
  ⟨fun _ _ _ _ => Finset.notMem_empty _, fun _ _ h => absurd h (Finset.notMem_empty _)⟩

variable {F} in
/-- Only the terminal and pending sets matter, and more sites may be closed. -/
theorem ReadsOK.mono {n : ℕ} {E0 : Finset (FullCoord H.L H.m PrivCoord)}
    {st st' : GlobalStageState H.L} (h : ReadsOK F n E0 st) (hst : ∀ x, Closed st x → Closed st' x) :
    ReadsOK F n E0 st' := ⟨h.slot, fun x r hx => hst x (h.phys x r hx)⟩

/-- **The sweep of stage `s`.**  All reads of its first trials, accepted or not, together with the
earlier reads satisfy the condition of stage `s + 1` for the state after the sweep. -/
theorem readsOK_sweep (s : Fin H.m) (ω : FullOmega H.L H.m PrivCoord PrivVal)
    (d : ∀ k, TileDecision (sched F A_pass signOf s) k) (st0 : GlobalStageState H.L)
    {E0 : Finset (FullCoord H.L H.m PrivCoord)} (hE : ReadsOK F s.val E0 st0)
    (hal : ∀ j (hj : j < (sched F A_pass signOf s).order.length),
      (d (sched F A_pass signOf s).order[j]).accept = true →
      (mainEndM (sched F A_pass signOf s) ω (prefixAccM (sched F A_pass signOf s) ω d st0 j)
        (sched F A_pass signOf s).order[j]).spatialAlarm = false) :
    ReadsOK F (s.val + 1)
      (runHist F A_pass signOf s ω d st0 E0 (sched F A_pass signOf s).order.length)
      (sweepEndM (sched F A_pass signOf s) ω d st0) := by
  constructor
  · intro s' hs' k j hm
    rcases Finset.mem_union.1 hm with h | h
    · exact hE.slot s' (by omega) k j h
    · obtain ⟨i, _, h⟩ := Finset.mem_biUnion.1 h
      split_ifs at h with hi
      · obtain ⟨c, _, hc⟩ := Finset.mem_image.1 h
        cases c with
        | slot j' =>
          have h1 := (fullEmb_slot (F.S s (sched F A_pass signOf s).order[i]) j').symm.trans hc
          simp only [Sum.inr.injEq] at h1
          have h2 := (F.inj _ _ _ _ _ _ h1).1
          rw [← h2] at hs'
          omega
        | phys x r =>
          exact physCoord_ne_priv s.val x.1 r _
            ((fullEmb_phys (F.S s (sched F A_pass signOf s).order[i]) x r).symm.trans hc)
      · exact absurd h (Finset.notMem_empty _)
  · intro x r hx
    rw [physCoord_succ] at hx
    refine closed_sweepEndM _ ω d st0 ?_
    rcases Finset.mem_union.1 hx with h | h
    · exact (closed_iff_inel _ x).2 (inel_prefixAccM _ ω d st0 (Nat.zero_le _) le_rfl
        ((closed_iff_inel st0 x).1 (hE.phys x _ h)))
    · obtain ⟨i, hij, h⟩ := Finset.mem_biUnion.1 h
      split_ifs at h with hi
      swap
      · exact absurd h (Finset.notMem_empty _)
      obtain ⟨c, hcr, hc⟩ := Finset.mem_image.1 h
      cases c with
      | slot k =>
        exact absurd ((fullEmb_slot (F.S s (sched F A_pass signOf s).order[i]) k).symm.trans hc).symm
          (physCoord_ne_priv _ _ _ _)
      | phys y r' =>
        obtain ⟨hyx, hr⟩ := physCoord_inj s.val
          ((fullEmb_phys (F.S s (sched F A_pass signOf s).order[i]) y r').symm.trans hc)
        rcases sweep_reads (sched F A_pass signOf s) ω d st0 (fun k => I.K0_sub_test s k false) hal
          le_rfl i hi hi y r' hcr with h1 | ⟨h0, _⟩
        · rw [← hyx]; exact (closed_iff _ _).2 h1
        · rw [hr] at h0
          exact absurd h0 (Nat.succ_ne_zero _)

/-- **Reads `R` of the heat trials at the commit after the sweep to stage `n`**, at one energy: `pre` is
the state after sweep and reset, `V` the installed set, `Fp` the set of sites made pending.  Heat
draws are not tile draws; a site whose unread suffix was touched is installed, made pending, or was
closed already. -/
structure CommitReadsOK (n : ℕ) (pre : GlobalStageState H.L) (V Fp : Finset (Torus3D H.L))
    (R : Finset (FullCoord H.L H.m PrivCoord)) : Prop where
  slot : ∀ (s' : Fin H.m) k j,
    (Sum.inr (Sum.inr ((F.S s' k).slotCoord j)) : FullCoord H.L H.m PrivCoord) ∉ R
  phys : ∀ x r, physCoord H PrivCoord n x r ∈ R →
    x ∈ V ∨ x ∈ Fp ∨ x ∈ pre.pendingSet ∨ x ∈ pre.terminalSet

variable {F} in
/-- **The commit**: `st'` has the pending and terminal sets of the commit rule. -/
theorem readsOK_commit {n : ℕ} {E0 R : Finset (FullCoord H.L H.m PrivCoord)}
    {pre st' : GlobalStageState H.L} {V Fp : Finset (Torus3D H.L)} (hE : ReadsOK F n E0 pre)
    (hR : CommitReadsOK F n pre V Fp R)
    (hp : st'.pendingSet = (pre.pendingSet ∪ (Fp ∩ pre.activeSet)) \ V)
    (ht : st'.terminalSet = pre.terminalSet ∪ V) : ReadsOK F n (E0 ∪ R) st' := by
  have hcl : ∀ x, x ∈ V ∨ x ∈ Fp ∨ x ∈ pre.pendingSet ∨ x ∈ pre.terminalSet → Closed st' x := by
    intro x hx
    by_cases hV : x ∈ V
    · exact Or.inl (ht ▸ Finset.mem_union_right _ hV)
    by_cases hT : x ∈ pre.terminalSet
    · exact Or.inl (ht ▸ Finset.mem_union_left _ hT)
    refine Or.inr (hp ▸ Finset.mem_sdiff.2 ⟨?_, hV⟩)
    rcases hx with h | h | h | h
    · exact absurd h hV
    · refine Finset.mem_union_right _ (Finset.mem_inter.2 ⟨h, ?_⟩)
      simpa [GlobalStageState.activeSet, GlobalStageState.terminalSet] using hT
    · exact Finset.mem_union_left _ h
    · exact absurd h hT
  refine ⟨fun s' hs' k j h => ?_, fun x r h => ?_⟩
  · exact (Finset.mem_union.1 h).elim (hE.slot s' hs' k j) (hR.slot s' k j)
  · rcases Finset.mem_union.1 h with h | h
    · exact hcl x ((hE.phys x r h).elim (fun h => Or.inr (Or.inr (Or.inr h)))
        fun h => Or.inr (Or.inr (Or.inl h)))
    · exact hcl x (hR.phys x r h)

end Stage

/-! ## 3. The run -/

section Run

variable {S0 : Stage0StartData P H} {J : RepairedStageReplayInputs P H}
  {I : SchedInp P H} (F : SeedFam J.P_priv I J.privSite) (A_pass : ℝ)
  (signOf : GlobalStageState H.L → Torus3D H.L → Bool)
  (dec : FullOmega H.L H.m J.PrivCoord J.PrivVal → (s : Fin H.m) → (ℝ → GlobalStageState H.L) →
    ℝ → ∀ k, TileDecision (runSched F A_pass signOf s) k)
  (HR : FullOmega H.L H.m J.PrivCoord J.PrivVal → ℕ → ℝ → Finset (FullCoord H.L H.m J.PrivCoord))

/-- **Coordinates read at the energy `E` before stage `k`**: the first trials of the sweeps of the
stages below `k` and, at clearing stages, the reads `HR ω i E` of the heat trials after sweep `i`. -/
def runReads (S0 : Stage0StartData P H) (ω : FullOmega H.L H.m J.PrivCoord J.PrivVal) (E : ℝ) :
    (k : ℕ) → k ≤ H.m → Finset (FullCoord H.L H.m J.PrivCoord)
  | 0, _ => ∅
  | k + 1, hk =>
    runHist F A_pass signOf ⟨k, Nat.lt_of_succ_le hk⟩ ω
        (dec ω ⟨k, Nat.lt_of_succ_le hk⟩ (repairedRun P H S0 J ω k (Nat.le_of_succ_le hk)).state E)
        ((repairedRun P H S0 J ω k (Nat.le_of_succ_le hk)).state E)
        (runReads S0 ω E k (Nat.le_of_succ_le hk))
        (sched F A_pass signOf ⟨k, Nat.lt_of_succ_le hk⟩).order.length ∪
      if k + 1 ≤ H.J_clear then HR ω k E else ∅

/-- **Named input**: the heat reads of the run satisfy `CommitReadsOK`. -/
def RunCommitReadsOK (R : RunCommitData P H S0 J) : Prop :=
  ∀ (ω : FullOmega H.L H.m J.PrivCoord J.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m)
    (hclear : k + 1 ≤ H.J_clear) (E : ℝ), E ∈ Set.Ioo P.u P.v →
    E ∉ ((R.D ω k hk hclear).stageCuts : Set ℝ) →
    CommitReadsOK F (k + 1) ((runSweepOut P H S0 J ω k hk).nextState E)
      ((R.D ω k hk hclear).V_del E) ((R.D ω k hk hclear).failPending E) (HR ω k E)

variable {F A_pass signOf dec HR} in
/-- **Reads before every stage of the run.**  `hrun` ties the run's sweep output to the execution,
`hsound` is the soundness of the decisions, `hR` the condition on the heat reads. -/
theorem readsOK_run (R : RunCommitData P H S0 J)
    (hrun : RunSweepSets (J := J) S0 fun ω s st E =>
      sweepEndM (runSched F A_pass signOf s) ω (dec ω s st E) (st E))
    (hsound : RunSound F A_pass signOf dec S0) (hR : RunCommitReadsOK F HR R)
    (ω : FullOmega H.L H.m J.PrivCoord J.PrivVal) {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v)
    (k : ℕ) (hk : k ≤ H.m) (hnc : E ∉ ((repairedRun P H S0 J ω k hk).cuts : Set ℝ)) :
    ReadsOK F k (runReads F A_pass signOf dec HR S0 ω E k hk)
      ((repairedRun P H S0 J ω k hk).state E) := by
  induction k with
  | zero => exact readsOK_empty F 0 _
  | succ k ih =>
    have hsw : E ∉ ((runSweepOut P H S0 J ω k hk).stageCuts : Set ℝ) := fun h =>
      hnc (runSweepOut_cuts_sub ω k hk h)
    have ih := ih (Nat.le_of_succ_le hk) fun h => hsw (run_cuts_sub_sweep ω k hk h)
    have h1 := readsOK_sweep F A_pass signOf ⟨k, Nat.lt_of_succ_le hk⟩ ω
      (dec ω ⟨k, Nat.lt_of_succ_le hk⟩ (repairedRun P H S0 J ω k (Nat.le_of_succ_le hk)).state E)
      _ ih fun j hj ha => alarmSound_of_sound _ ω _ _ (hsound ω k hk E hE hsw) j hj ha
    have h2 := h1.mono (st' := (runSweepOut P H S0 J ω k hk).nextState E) fun x hx => by
      unfold Closed at hx ⊢
      rw [hrun.1 ω k hk E hE hsw, hrun.2 ω k hk E hE hsw]
      exact hx
    change ReadsOK F (k + 1) _ ((repairedStep P H J ω ⟨k, Nat.lt_of_succ_le hk⟩
      (repairedRun P H S0 J ω k (Nat.le_of_succ_le hk))).nextState E)
    change E ∉ ((repairedStep P H J ω ⟨k, Nat.lt_of_succ_le hk⟩
      (repairedRun P H S0 J ω k (Nat.le_of_succ_le hk))).stageCuts : Set ℝ) at hnc
    unfold runReads
    unfold repairedStep at hnc ⊢
    by_cases hc : k + 1 ≤ H.J_clear
    · rw [dite_eq_left hc] at hnc ⊢
      rw [ite_eq_left hc]
      have hnc' : E ∉ ((R.D ω k hk hc).stageCuts : Set ℝ) := by
        rw [← R.cuts_eq ω k hk hc]; exact hnc
      exact readsOK_commit h2 (hR ω k hk hc E hE hnc') (R.pendingSet_eq ω k hk hc E)
        (R.terminalSet_eq ω k hk hc E)
    · rw [dite_eq_right hc]
      rw [ite_eq_right hc, Finset.union_empty]
      exact h2

variable {F A_pass signOf dec HR} in
/-- **`EntryReadsOK` at the start of every sweep of the run.** -/
theorem entryReadsOK_run (R : RunCommitData P H S0 J)
    (hrun : RunSweepSets (J := J) S0 fun ω s st E =>
      sweepEndM (runSched F A_pass signOf s) ω (dec ω s st E) (st E))
    (hsound : RunSound F A_pass signOf dec S0) (hR : RunCommitReadsOK F HR R)
    (ω : FullOmega H.L H.m J.PrivCoord J.PrivVal) {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v)
    (s : Fin H.m) (hnc : E ∉ ((repairedRun P H S0 J ω s.val s.isLt.le).cuts : Set ℝ)) :
    EntryReadsOK F s (runReads F A_pass signOf dec HR S0 ω E s.val s.isLt.le)
      ((repairedRun P H S0 J ω s.val s.isLt.le).state E) :=
  (readsOK_run R hrun hsound hR ω hE s.val s.isLt.le hnc).entry

end Run

end

end Anderson3D.GapA.Sched
