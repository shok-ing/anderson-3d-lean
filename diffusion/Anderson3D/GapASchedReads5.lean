import Anderson3D.GapASchedReads4
import Anderson3D.GapASchedReads
import Anderson3D.GapCCommit

/-!
# Part A, concrete schedule 12: the conditional tile law along the run over all stages

* `stReads_ok`: no slot draw of a later stage was read, and a flip of a later stage which was read
  belongs to a terminal or pending site.
* `RunGood s j`: `E` is off the clearing cuts before stage `s`, and accepted tiles before position `j`
  of stage `s` had no alarm.  `runGood_const`: it is constant on the history cylinders.
* `runFail_cyl_le`, `runFail_le`: the conditional tile law for the exact run at the energy `E`.  The only
  inputs left are the validity of the stored data and the numerical bound under the fed law.
-/

namespace Anderson3D.GapA.Sched

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapAProb Anderson3D.GapA.Exec Anderson3D.OrdinaryTile.GapACond Anderson3D.GapLoc
open Anderson3D.SweepReset Anderson3D.StageTrans
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool)
  (D : RunLoc fun s : Fin H.m => sched F A_pass signOf s) (u v : ℝ) (e1 e2 : ResetFun H)
  (S0 : GlobalStageState H.L) (E : ℝ)

/-! ## 1. The exact run at a position -/

/-- Accumulator of the exact run before position `j` of stage `s`. -/
def runAcc (s : Fin H.m) (j : ℕ) (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    SweepAccM H.L (sched F A_pass signOf s).nT :=
  ownAcc F A_pass signOf s (D.sweep s) u v (fun ω => exState D u v e1 e2 S0 E ω s)
    (fun ω => runPair D u v ω s) E j ω

/-- Coordinates read by the exact run before position `j` of stage `s`. -/
def runRd (s : Fin H.m) (j : ℕ) (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    Finset (FullCoord H.L H.m PrivCoord) :=
  ownHist F A_pass signOf s (D.sweep s) u v (fun ω => exState D u v e1 e2 S0 E ω s)
    (fun ω => runPair D u v ω s) (fun ω => stReads F A_pass signOf D u v e1 e2 S0 E ω s) E j ω

/-- Samples which agree with `ω` on these coordinates. -/
def runAtom (s : Fin H.m) (j : ℕ) (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    Finset (FullOmega H.L H.m PrivCoord PrivVal) := histCyl ω (runRd F A_pass signOf D u v e1 e2 S0 E s j ω)

/-- **Numerical failure of the first trial of tile `k` at position `j` of stage `s` of the exact run.** -/
def runFail (s : Fin H.m) (j : ℕ) (k : Fin (sched F A_pass signOf s).nT) :
    Finset (FullOmega H.L H.m PrivCoord PrivVal) :=
  posFail F A_pass signOf s (D.sweep s) u v (fun ω => exState D u v e1 e2 S0 E ω s)
    (fun ω => runPair D u v ω s) E j k

/-- Accepted tiles before position `j` of stage `s` had no alarm. -/
def AlarmGood (s : Fin H.m) (j : ℕ) (ω : FullOmega H.L H.m PrivCoord PrivVal) : Prop :=
  ∀ i (hi : i < (sched F A_pass signOf s).order.length), i < j →
    (sweepDec (D.sweep s) u v ω (runPair D u v ω s) E (sched F A_pass signOf s).order[i]).accept = true →
    (mainEndM (sched F A_pass signOf s) ω (runAcc F A_pass signOf D u v e1 e2 S0 E s i ω)
      (sched F A_pass signOf s).order[i]).spatialAlarm = false

/-- **Good samples** at position `j` of stage `s`. -/
structure RunGood (s : Fin H.m) (j : ℕ) (ω : FullOmega H.L H.m PrivCoord PrivVal) : Prop where
  clear : ClearGood D u v E s ω
  before : ∀ s' : Fin H.m, s'.val < s.val →
    AlarmGood F A_pass signOf D u v e1 e2 S0 E s' (sched F A_pass signOf s').order.length ω
  now : AlarmGood F A_pass signOf D u v e1 e2 S0 E s j ω

variable {F A_pass signOf D u v e1 e2 S0 E}

/-- One stage of reads. -/
lemma stReads_succ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) :
    stReads F A_pass signOf D u v e1 e2 S0 E ω (s.val + 1) =
      runRd F A_pass signOf D u v e1 e2 S0 E s (sched F A_pass signOf s).order.length ω ∪
        if s.val + 1 ≤ H.J_clear then trueSignReads (clearV D u v ω s (runPair D u v ω s) E ∪
          clearF D u v ω s (runPair D u v ω s) E) else ∅ := dite_eq_left s.isLt

lemma stReads_mono (ω : FullOmega H.L H.m PrivCoord PrivVal) {a b : ℕ} (h : a ≤ b) :
    stReads F A_pass signOf D u v e1 e2 S0 E ω a ⊆ stReads F A_pass signOf D u v e1 e2 S0 E ω b := by
  induction b, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ b _ ih =>
    refine ih.trans ?_
    by_cases hb : b < H.m
    · rw [stReads_succ ω ⟨b, hb⟩]
      exact (sub_runHist F A_pass signOf ⟨b, hb⟩ ω _ _ _ _).trans Finset.subset_union_left
    · have e : stReads F A_pass signOf D u v e1 e2 S0 E ω (b + 1) =
          stReads F A_pass signOf D u v e1 e2 S0 E ω b := dite_eq_right hb
      rw [e]

/-! ## 2. Reads and closed sites -/

/-- The commit closes the sites whose signs were read. -/
lemma readsOK_exStage {s : Fin H.m} {ω : FullOmega H.L H.m PrivCoord PrivVal} {p : Pr H}
    {st : GlobalStageState H.L} {R : Finset (FullCoord H.L H.m PrivCoord)}
    (h : ReadsOK F (s.val + 1) R
      (sweepEndM (sched F A_pass signOf s) ω (sweepDec (D.sweep s) u v ω p E) st)) :
    ReadsOK F (s.val + 1) (R ∪ if s.val + 1 ≤ H.J_clear then
        trueSignReads (clearV D u v ω s p E ∪ clearF D u v ω s p E) else ∅)
      (exStage D u v e1 e2 E ω s p st) := by
  have h1 : ReadsOK F (s.val + 1) R (exMid D u v e1 E ω s p st) := h.mono fun _ hx => hx
  by_cases hc : s.val + 1 ≤ H.J_clear
  · have e : exStage D u v e1 e2 E ω s p st = updateActiveR (exCommit D u v e1 E ω s p st) (e2 s _)
        fun i => mid2Val D u v ω s p E i.1 := ite_eq_left hc
    rw [e, ite_eq_left hc]
    refine ReadsOK.mono (st := exCommit D u v e1 E ω s p st) ?_ fun _ hx => hx
    refine readsOK_commit h1 (V := clearV D u v ω s p E) (Fp := clearF D u v ω s p E) ⟨?_, ?_⟩
      (Anderson3D.GapC.applySimultaneousCommit_pendingSet _ _ _ _ _) (applySimultaneousCommit_terminalSet _ _ _ _ _)
    · exact fun s' k j hm => mem_trueSignReads.1 _ hm
    · intro x r hm
      rcases Finset.mem_union.1 (mem_trueSignReads.2 _ _ _ hm) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
  · have e : exStage D u v e1 e2 E ω s p st = exMid D u v e1 E ω s p st := ite_eq_right hc
    rw [e, ite_eq_right hc, Finset.union_empty]
    exact h1

/-- **Reads before every stage of the exact run.** -/
theorem stReads_ok (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : ℕ) (hs : s ≤ H.m)
    (hal : ∀ s' : Fin H.m, s'.val < s →
      AlarmGood F A_pass signOf D u v e1 e2 S0 E s' (sched F A_pass signOf s').order.length ω) :
    ReadsOK F s (stReads F A_pass signOf D u v e1 e2 S0 E ω s) (exState D u v e1 e2 S0 E ω s) := by
  induction s with
  | zero => exact readsOK_empty F 0 _
  | succ s ih =>
    have h1 := ih (by omega) fun s' h => hal s' (by omega)
    have h2 := readsOK_sweep F A_pass signOf ⟨s, hs⟩ ω
      (sweepDec (D.sweep ⟨s, hs⟩) u v ω (runPair D u v ω s) E) _ h1
      fun j hj ha => hal ⟨s, hs⟩ (Nat.lt_succ_self s) j hj hj ha
    have q1 := exState_succ D u v e1 e2 S0 E ω ⟨s, hs⟩
    have q2 := stReads_succ (e1 := e1) (e2 := e2) (S0 := S0) (E := E) (D := D) (u := u) (v := v) ω ⟨s, hs⟩
    dsimp only at q1 q2
    rw [q1, q2]
    exact readsOK_exStage h2

/-! ## 3. Good samples -/

section Const

variable (hD : RunLocOK D u v) (hE : E ∈ Set.Ioo u v)
  (hη : ∀ s ω, (D.clear s).η ω = fullOmegaTrueSign ω)
  (h0 : HasRec S0 (fun x => ⟨eraseExact (D.r0 E x), 1, false⟩))

include hD hE hη h0

/-- **The state before the tile is constant on the atom.** -/
theorem runAcc_const (s : Fin H.m) {j : ℕ} (hj : j ≤ (sched F A_pass signOf s).order.length)
    {ω ω' : FullOmega H.L H.m PrivCoord PrivVal} (hg : ClearGood D u v E s ω)
    (hω : ω' ∈ runAtom F A_pass signOf D u v e1 e2 S0 E s j ω) :
    runAcc F A_pass signOf D u v e1 e2 S0 E s j ω' = runAcc F A_pass signOf D u v e1 e2 S0 E s j ω :=
  ownAcc_const u v (hD.sweep s) (entryConst_run hD hE hη h0 s) (fun ω => exState_storedEq hD h0 ω s) hg
    hω hj

/-- **The atoms of a position form a partition.** -/
theorem runAtom_const (s : Fin H.m) {j : ℕ} {ω ω' : FullOmega H.L H.m PrivCoord PrivVal}
    (hg : ClearGood D u v E s ω) (hω : ω' ∈ runAtom F A_pass signOf D u v e1 e2 S0 E s j ω) :
    runRd F A_pass signOf D u v e1 e2 S0 E s j ω' = runRd F A_pass signOf D u v e1 e2 S0 E s j ω ∧
    runAtom F A_pass signOf D u v e1 e2 S0 E s j ω' = runAtom F A_pass signOf D u v e1 e2 S0 E s j ω :=
  ⟨ownHist_const u v (hD.sweep s) (entryConst_run hD hE hη h0 s) (fun ω => exState_storedEq hD h0 ω s) hg hω,
    ownAtom_const u v (hD.sweep s) (entryConst_run hD hE hη h0 s) (fun ω => exState_storedEq hD h0 ω s) hg hω⟩

/-- Alarms of the prefix are constant on the atom. -/
theorem alarmGood_const (s : Fin H.m) {j : ℕ} (hj : j ≤ (sched F A_pass signOf s).order.length)
    {ω ω' : FullOmega H.L H.m PrivCoord PrivVal} (hg : ClearGood D u v E s ω)
    (hω : ω' ∈ runAtom F A_pass signOf D u v e1 e2 S0 E s j ω)
    (ha : AlarmGood F A_pass signOf D u v e1 e2 S0 E s j ω) :
    AlarmGood F A_pass signOf D u v e1 e2 S0 E s j ω' := by
  intro i hi hij hacc
  have hent := entryConst_run (e1 := e1) (e2 := e2) hD hE hη h0 s
  have hst := exState_storedEq (e1 := e1) (e2 := e2) hD h0 ω s
  have hpre := sched_prestate_const (hD.sweep s) u v (hent.node ω) (hent.node ω')
    (hent.same ω hg ω' (histCyl_anti (sub_runHist F A_pass signOf s ω _ _ _ _) hω)) hst hj hω
  have hsub : ω' ∈ runAtom F A_pass signOf D u v e1 e2 S0 E s i ω := by
    refine histCyl_anti ?_ hω
    exact Finset.union_subset_union_right (Finset.biUnion_subset_biUnion_of_subset_left _
      (Finset.range_subset_range.2 hij.le))
  have hrun : mainEndM (sched F A_pass signOf s) ω' (runAcc F A_pass signOf D u v e1 e2 S0 E s i ω)
      (sched F A_pass signOf s).order[i] = mainEndM (sched F A_pass signOf s) ω
      (runAcc F A_pass signOf D u v e1 e2 S0 E s i ω) (sched F A_pass signOf s).order[i] :=
    mainEndM_congr _ _ (histCyl_agree hω i hi hij)
  rw [runAcc_const hD hE hη h0 s hi.le hg hsub, hrun]
  exact ha i hi hij (by rw [← hpre.2.2 i hi hij]; exact hacc)

/-- **Good samples are a union of atoms.** -/
theorem runGood_const (s : Fin H.m) {j : ℕ} (hj : j ≤ (sched F A_pass signOf s).order.length)
    {ω ω' : FullOmega H.L H.m PrivCoord PrivVal} (hg : RunGood F A_pass signOf D u v e1 e2 S0 E s j ω)
    (hω : ω' ∈ runAtom F A_pass signOf D u v e1 e2 S0 E s j ω) :
    RunGood F A_pass signOf D u v e1 e2 S0 E s j ω' := by
  have hω0 := histCyl_anti (sub_runHist F A_pass signOf s ω _ _ _ _) hω
  refine ⟨(entryConst_run (e1 := e1) (e2 := e2) hD hE hη h0 s).good ω hg.clear ω' hω0, fun s' hs' => ?_,
    alarmGood_const hD hE hη h0 s hj hg.clear hω hg.now⟩
  refine alarmGood_const hD hE hη h0 s' le_rfl (fun s'' h => hg.clear s'' (h.trans hs')) ?_ (hg.before s' hs')
  refine histCyl_anti ?_ hω0
  refine Finset.Subset.trans ?_ (stReads_mono ω (Nat.succ_le_of_lt hs'))
  rw [Nat.succ_eq_add_one, stReads_succ ω s']
  exact Finset.subset_union_left

/-! ## 4. The conditional tile law -/

/-- **Conditional tile law of the exact run on one history cylinder.** -/
theorem runFail_cyl_le (s : Fin H.m) (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (hg : RunGood F A_pass signOf D u v e1 e2 S0 E s j ω) {b : ℝ}
    (hb : (@tileP (histFeed ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
          (runAcc F A_pass signOf D u v e1 e2 S0 E s j ω).st
          (histR0 F A_pass signOf s (runRd F A_pass signOf D u v e1 e2 S0 E s j ω)
            (sched F A_pass signOf s).order[j])
          (runAcc F A_pass signOf D u v e1 e2 S0 E s j ω).mass) P H _ _
          ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])).eventProb
        (trialFailM ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
          (runAcc F A_pass signOf D u v e1 e2 S0 E s j ω).st
          (runAcc F A_pass signOf D u v e1 e2 S0 E s j ω).mass
          (signOf (runAcc F A_pass signOf D u v e1 e2 S0 E s j ω).st) A_pass) ≤ b) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (runAtom F A_pass signOf D u v e1 e2 S0 E s j ω ∩
          runFail F A_pass signOf D u v e1 e2 S0 E s j (sched F A_pass signOf s).order[j]) ≤
      b * (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (runAtom F A_pass signOf D u v e1 e2 S0 E s j ω) :=
  posFail_cyl_le u v (hD.sweep s) (entryConst_run hD hE hη h0 s) (fun ω => exState_storedEq hD h0 ω s) j hj ω
    hg.clear (stReads_ok ω s.val s.isLt.le hg.before).entry hg.now hb

/-- **Conditional tile law of the exact run under a condition on the prestate.**  `Φ` is any condition
on the state before the tile and on the coordinates read before it; `b` bounds the failure of the tile
under its fed law at every good prestate with `Φ`. -/
theorem runFail_le (s : Fin H.m) (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length)
    (Φ : SweepAccM H.L (sched F A_pass signOf s).nT → Finset (FullCoord H.L H.m PrivCoord) → Prop)
    (G : Finset (FullOmega H.L H.m PrivCoord PrivVal))
    (hG : ∀ ω, ω ∈ G ↔ RunGood F A_pass signOf D u v e1 e2 S0 E s j ω ∧
      Φ (runAcc F A_pass signOf D u v e1 e2 S0 E s j ω) (runRd F A_pass signOf D u v e1 e2 S0 E s j ω))
    {b : ℝ}
    (hb : ∀ ω ∈ G, (@tileP (histFeed ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
          (runAcc F A_pass signOf D u v e1 e2 S0 E s j ω).st
          (histR0 F A_pass signOf s (runRd F A_pass signOf D u v e1 e2 S0 E s j ω)
            (sched F A_pass signOf s).order[j])
          (runAcc F A_pass signOf D u v e1 e2 S0 E s j ω).mass) P H _ _
          ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])).eventProb
        (trialFailM ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
          (runAcc F A_pass signOf D u v e1 e2 S0 E s j ω).st
          (runAcc F A_pass signOf D u v e1 e2 S0 E s j ω).mass
          (signOf (runAcc F A_pass signOf D u v e1 e2 S0 E s j ω).st) A_pass) ≤ b) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (G ∩ runFail F A_pass signOf D u v e1 e2 S0 E s j (sched F A_pass signOf s).order[j]) ≤
      b * (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb G := by
  refine posFail_le u v (hD.sweep s) (entryConst_run hD hE hη h0 s) (fun ω => exState_storedEq hD h0 ω s) j
    _ G (fun ω hω => ((hG ω).1 hω).1.clear) (fun ω hω ω' hω' => ?_)
    fun ω hω => runFail_cyl_le hD hE hη h0 s j hj ω ((hG ω).1 hω).1 (hb ω hω)
  obtain ⟨h1, h2⟩ := (hG ω).1 hω
  refine (hG ω').2 ⟨runGood_const hD hE hη h0 s hj.le h1 hω', ?_⟩
  rw [runAcc_const hD hE hη h0 s hj.le h1.clear hω', (runAtom_const hD hE hη h0 s h1.clear hω').1]
  exact h2

end Const

end

end Anderson3D.GapA.Sched
