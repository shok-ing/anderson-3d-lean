import Anderson3D.MsdLocColour
import Anderson3D.MsdLocAtom
import Anderson3D.MomThmADef
import Anderson3D.AugSweepLink
import Anderson3D.MomLocAv

/-!
# The sweeps of the finished run as data of `sweep_obs`

Moment proof, steps 10 to 12, for `Dens.run3`.

* `run_state_ex`: the state at a boundary is the state of the exact run.
* `AlT`: the samples alive before the tile at position `j` of the stage `n + 1`.
* **`run_sweepIn`**: the instance of `SweepIn`, for a late stage, with the moduli `avS` and the error `zeS`.
-/

namespace Anderson3D.MomRun

open scoped BigOperators
open Finset
open Anderson3D Anderson3D.StageState Anderson3D.GapC Anderson3D.Msd
open AndersonTools
open Anderson3D.Operator Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapAL Anderson3D.GapAUniform
open Anderson3D.Multiscale Anderson3D.SweepReset Anderson3D.Stage0Discharge
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry Anderson3D.AugSweep Anderson3D.Buf0
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.GapALegal

noncomputable section

set_option linter.unusedSectionVars false

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

section State

variable {k : Consts3 ha hab hb} {z : Hz k} {T : StoredData z.I}

/-- **The state at a boundary before the last one is the state of the exact run.** -/
theorem run_state_ex (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T) (h4 : JoinRow z T)
    (h5 : SecondNearRow z T) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om) (n : ℕ) (hn : n + 1 ≤ z.H.m)
    {E : ℝ} (hE : E ∈ Set.Ioo z.P.u z.P.v) (hc : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ)) :
    (run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E =
      exState (RL3 z T) z.P.u z.P.v (rst1 z) (rst2 z) (initStageState z.P z.H z.S0 E) E ω n := by
  have V := run_stageView L h1 h2 h3 h4 h5 G ω n hn hE hc
  exact Pin.exAt (s := ⟨n, hn⟩) V.buf.2.rest.2 hE (mem_execCuts_of_prev V.off)

end State

variable {c : Consts4 ha hab hb}

section Run

variable (V : ViolRows c) (z : Hz c.k) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS)

/-- The accumulator of the stage `n + 1`. -/
abbrev accR (n : ℕ) (hn : n + 1 ≤ z.H.m) (E : ℝ) (j : ℕ) (ω : z.Om) :
    SweepAccM z.H.L (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).nT :=
  runAcc3 (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join (c.second z) G n hn E j ω

open Classical in
/-- **Alive before the tile at position `j` of the stage `n + 1`.** -/
def AlT (E : ℝ) (j₀ n : ℕ) (hn : n + 1 ≤ z.H.m) (j : ℕ) : Finset z.Om :=
  univ.filter fun ω => (∀ i (hi : i ≤ n), j₀ ≤ i →
      ((runOf (V.rows z) G ω i (hi.trans (Nat.le_of_succ_le hn))).state E).pendingSet = ∅) ∧
    (∀ i (hi : i < n), j₀ ≤ i → ∀ l hl, ω ∉ badAt (privFam z.I) (aPass3 c.k.Cin) stageSign
      ⟨i, lt_of_lt_of_le hi (Nat.le_of_succ_le hn)⟩ l hl (accR V z G i (Nat.succ_le_of_lt (lt_of_lt_of_le hi (Nat.le_of_succ_le hn))) E l)) ∧
    ∀ l hl, l < j → ω ∉ badAt (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩ l hl (accR V z G n hn E l)

lemma mem_AlT {E : ℝ} {j₀ n : ℕ} {hn : n + 1 ≤ z.H.m} {j : ℕ} {ω : z.Om} : ω ∈ AlT V z G E j₀ n hn j ↔
    (∀ i (hi : i ≤ n), j₀ ≤ i → ((runOf (V.rows z) G ω i (hi.trans (Nat.le_of_succ_le hn))).state E).pendingSet = ∅) ∧
    (∀ i (hi : i < n), j₀ ≤ i → ∀ l hl, ω ∉ badAt (privFam z.I) (aPass3 c.k.Cin) stageSign
      ⟨i, lt_of_lt_of_le hi (Nat.le_of_succ_le hn)⟩ l hl (accR V z G i (Nat.succ_le_of_lt (lt_of_lt_of_le hi (Nat.le_of_succ_le hn))) E l)) ∧
    ∀ l hl, l < j → ω ∉ badAt (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩ l hl (accR V z G n hn E l) := by
  classical
  unfold AlT
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- **The sweep of the stage `n + 1` of the run.** -/
theorem run_sweepIn (hsm : ∀ (z : Hz c.k) (s : Fin z.H.m) i, SlotSmall (z.I.cfg s i false) c.C_pre) {C : ℝ} (hF : FinTail C c.k)
    {N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ} {n₀ : ReplayNode z.H.L z.P.Nc z.H.m → ℕ}
    (G₀ : DagRow z (stdT c.k c.D z) N n₀) (n : ℕ) (hn : n + 1 ≤ z.H.m) (hl : Late z n)
    (he : sitC (refP c.k) * Real.sqrt (z.H.clock n) ≤ (refP c.k).c_A / 2)
    {E : ℝ} (hE : E ∈ Set.Ioo z.P.u z.P.v) (hoff : E ∉ excE V z G₀ G)
    {j₀ : ℕ} (hj₀ : j₀ ≤ n) {B_cap : ℕ} {β η lo up bm : ℝ}
    (h1 : ∀ i, TileSm ((sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).cfg i) c.C_pre B_cap β (zeS c.k (z.H.clock n)) η
      lo up bm)
    (h3 : zeS c.k (z.H.clock n) ≤ 1) (h4 : z.H.clock n ^ (1 / 2 : ℝ) ≤ η)
    (h5 : (1 + zeS c.k (z.H.clock n)) ^ 2 * (1 - β) * (1 + xiC C (z.H.clock n)) ≤ 1 - η)
    (h6 : z.H.clock n ≤ schedTstar z.I.B) :
    SweepIn C (privFam z.I) (aPass3 c.k.Cin) c.C_pre stageSign ⟨n, hn⟩ (accR V z G n hn E)
      (fun ω => (Ex3 z (stdT c.k c.D z)).dec ω ⟨n, hn⟩ (runOf (V.rows z) G ω n (Nat.le_of_succ_le hn)).state E)
      (fun ω => (runOf (V.rows z) G ω n (Nat.le_of_succ_le hn)).state E)
      (fun j hj => tileAtom (RL3 z (stdT c.k c.D z)) (rst1 z) (rst2 z) (initStageState z.P z.H z.S0) ⟨n, hn⟩
            (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order[j] E)
      (fun j hj => runFed (RL3 z (stdT c.k c.D z)) (rst1 z) (rst2 z) (initStageState z.P z.H z.S0) ⟨n, hn⟩ E j hj)
      (AlT V z G E j₀ n hn)
      (fun ω => avS c.k (z.H.clock n) ((runOf (V.rows z) G ω n (Nat.le_of_succ_le hn)).state E))
      B_cap β (zeS c.k (z.H.clock n)) η lo up bm := by
  have hc := fun (ω : z.Om) i (hi : i ≤ z.H.m) => excE_cuts V z G₀ G hoff ω i hi
  obtain ⟨_, _, hlink⟩ := run_tileLink V hsm
  have hL := fun i (hi : i + 1 ≤ z.H.m) j hj => ((hlink z G₀ G i hi E hE hoff).1 j hj).1
  have hD := schedRunLocOK (privFam z.I) (aPass3 c.k.Cin) c.k.B0 c.k.C₅ (c.loc z).ok z.S0
  have hoff' : E ∉ offSet (RL3 z (stdT c.k c.D z)) (bad3 (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z)
      (V.rows z).join (c.second z) G₀) := fun h => hoff (Finset.mem_union_left _ h)
  have hrec : ∀ ω : z.Om, HasRec (initStageState z.P z.H z.S0 E) (fun x => ⟨eraseExact ((RL3 z (stdT c.k c.D z)).r0 E x), 1, false⟩) :=
    fun ω => (sched_start0 (privFam z.I) (aPass3 c.k.Cin) c.k.B0 c.k.C₅ (stdT c.k c.D z) z.S0 ω).1 E hE fun h =>
      off_bad hoff' ω (init_sub_bad3 (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z)
        (V.rows z).join (c.second z) G₀ ω h)
  have hacc := fun i (hi : i + 1 ≤ z.H.m) => runAcc3_eq (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join
    (c.second z) G i hi hE fun ω => hc ω (i + 1) hi
  have hst := fun (ω : z.Om) i (hi : i + 1 ≤ z.H.m) => run_state_ex (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z)
    (V.rows z).join (c.second z) G ω i hi hE (hc ω (i + 1) hi)
  have hat : ∀ j (hj : j < (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order.length) (ω : z.Om),
      tileAtom (RL3 z (stdT c.k c.D z)) (rst1 z) (rst2 z) (initStageState z.P z.H z.S0) ⟨n, hn⟩
        (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order[j] E ω =
      runAtom (privFam z.I) (aPass3 c.k.Cin) stageSign (RL3 z (stdT c.k c.D z)) z.P.u z.P.v (rst1 z) (rst2 z)
        (initStageState z.P z.H z.S0 E) E ⟨n, hn⟩ j ω := fun j hj ω =>
    congrArg (fun i => runAtom (privFam z.I) (aPass3 c.k.Cin) stageSign (RL3 z (stdT c.k c.D z)) z.P.u z.P.v (rst1 z) (rst2 z)
        (initStageState z.P z.H z.S0 E) E ⟨n, hn⟩ i ω)
      ((sched_valid (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order_nodup.idxOf_getElem j hj)
  have hgp : ∀ s' : Fin z.H.m, GoodPre (privFam z.I) (aPass3 c.k.Cin) stageSign (RL3 z (stdT c.k c.D z)) z.P.u z.P.v (rst1 z) (rst2 z)
      (initStageState z.P z.H z.S0 E) E s' := by
    intro s' j hj ω hω
    have h' := fun q => (hL s'.val s'.isLt j hj).good ω q _ le_rfl
    dsimp only at h'
    rw [hacc s'.val s'.isLt j] at h'
    exact h' hω
  have hal : ∀ j (ω : z.Om), ω ∈ AlT V z G E j₀ n hn j ↔ AliveAt (privFam z.I) (aPass3 c.k.Cin) stageSign (RL3 z (stdT c.k c.D z))
      z.P.u z.P.v (rst1 z) (rst2 z) (initStageState z.P z.H z.S0 E) E j₀ ⟨n, hn⟩ j ω := by
    intro j ω
    rw [mem_AlT]
    unfold AliveAt
    refine and_congr ⟨fun h i h1 h2 => ?_, fun h i h1 h2 => ?_⟩ (and_congr ⟨fun h s' h1 h2 l hl => ?_, fun h i h1 h2 l hl => ?_⟩
      ⟨fun h l hl hlj => ?_, fun h l hl hlj => ?_⟩)
    · rw [← hst ω i (Nat.succ_le_of_lt (lt_of_le_of_lt h2 hn))]; exact h i h2 h1
    · rw [hst ω i (Nat.succ_le_of_lt (lt_of_le_of_lt h1 hn))]; exact h i h2 h1
    · have q := h s'.val h2 h1 l hl
      unfold accR at q
      rw [hacc s'.val s'.isLt l] at q; exact q
    · unfold accR
      rw [hacc i (Nat.succ_le_of_lt (lt_of_lt_of_le h1 (Nat.le_of_succ_le hn))) l]
      exact h ⟨i, lt_of_lt_of_le h1 (Nat.le_of_succ_le hn)⟩ h2 h1 l hl
    · have q := h l hl hlj
      unfold accR at q
      rw [hacc n hn l] at q; exact q
    · unfold accR
      rw [hacc n hn l]; exact h l hl hlj
  refine ⟨fun j hj => hL n hn j hj, fun j ω => runAcc3_def _ _ _ _ _ _ G n hn E j ω, fun ω => ?_, fun j ω hω => ?_,
    fun j hj ω hω ω' hω' => ?_, fun j hj ω hω => ?_, fun j hj ω _ ω' hω' => ?_, h1, fun j hj ω _ i₀ hi₀ w hg => ?_, h3, h4, h5, h6⟩
  · exact hF z (stdT c.k c.D z) (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join (c.second z) G ω n hn E hE
      (hc ω (n + 1) hn)
  · rw [hal] at hω ⊢
    exact ⟨hω.1, hω.2.1, fun i hi hij => hω.2.2 i hi (hij.trans (Nat.lt_succ_self j))⟩
  · rw [hat j hj] at hω'
    rw [hal] at hω ⊢
    exact (alive_atom hD hE (fun _ _ => rfl) (hrec ω) j₀ (off_good hoff' n ω) hω' (fun s' _ _ => hgp s') hj₀).2 hω
  · exact ((mem_AlT V z G).1 hω).2.2 j hj (Nat.lt_succ_self j)
  · rw [hat j hj] at hω'
    have q := state_atom hD hE (fun _ _ => rfl) (hrec ω) (off_good hoff' n ω) hω' (n := n) le_rfl
    rw [hst ω' n hn, hst ω n hn, q]
  · exact run_avOk _ _ _ _ _ _ G ω n hn hl hE (hc ω (n + 1) hn) he j hj i₀ hi₀ w hg

end Run

end

end Anderson3D.MomRun
