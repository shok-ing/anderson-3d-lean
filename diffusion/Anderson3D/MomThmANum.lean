import Anderson3D.MomThmAStart
import Anderson3D.MsdGood
import Anderson3D.MomAvgRun

/-!
# Theorem A, part 1: the event `Num(E)` and the run alive to the end

Moment proof, step 2 (the event `Num(E)`) and step 1 (killing).

* `badEv_anti`: the bad event decreases when the reach grows.
* `not_alarmAt`: off `badEv`, no first trial of a stage from `j₀` on has a spatial alarm, whatever its entering state is. The alarm
  is a property of the flips alone, and `badEv` contains the late alarm events of these stages.
* `failR_prob`: the inner failure of one first trial of the run at a fixed energy has probability at most
  `exp (-c_fail t_{n+1} ^ (-γ_fail))`, off a finite set of energies.
* `numEv`: the event `Num(E)`, the union of these failures over the stages from `j₀` on and over the tiles; `numEv_prob`.
* **`alive_of_good`**: off `badEv` and off `Num(E)` the run is alive at the last boundary (`Al`), at every energy off the cuts.
-/

namespace Anderson3D.MomRun.ThmA

open scoped BigOperators
open Finset
open Anderson3D Anderson3D.StageState Anderson3D.GapC Anderson3D.Msd
open AndersonTools
open Anderson3D.Multiscale
open Anderson3D.Multiscale.MasterRepair (coreOfRun ReplayCore)
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry Anderson3D.AugSweep Anderson3D.Buf0
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue

noncomputable section

/-! ## The bad event and the reach -/

section Reach

variable {P : ScaleParams} {H : HorizonConfig P}

lemma reach_anti (I : ReplayCore P H) (x : Torus3D H.L) {r r' : ℕ} (h : r ≤ r') : reachEv I x r' ⊆ reachEv I x r := by
  intro ω hω
  simp only [reachEv, RE, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  obtain ⟨n, γ, h0, h1, h2, h3⟩ := hω
  exact ⟨n, γ, h0, h1, h2, h.trans h3⟩

/-- **The bad event decreases when the reach grows.** -/
lemma badEv_anti (I : ReplayCore P H) (j₀ : ℕ) {r r' : ℕ} (h : r ≤ r') : badEv I j₀ r' ⊆ badEv I j₀ r := by
  intro ω hω
  unfold badEv at hω ⊢
  rcases Finset.mem_union.1 hω with h1 | h1
  · obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.1 h1
    refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨x, Finset.mem_univ _, ?_⟩)
    rcases Finset.mem_union.1 hx with h2 | h2
    · exact Finset.mem_union_left _ h2
    · exact Finset.mem_union_right _ (reach_anti I x h h2)
  · exact Finset.mem_union_right _ h1

end Reach

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

/-! ## The alarm lies in the bad event -/

/-- **Off `badEv`, no alarm in a first trial of a stage from `j₀` on**, for every entering state. -/
theorem not_alarmAt (R : Rows k) (z : Hz k) {j₀ r : ℕ} {ω : z.Om} (hω : ω ∉ badEv (coreOfRun (R.inp z) (R.geo z)) j₀ r)
    (s : Fin z.H.m) (hs : j₀ ≤ s.val) (j : ℕ) (hj : j < (sched (privFam z.I) (aPass3 k.Cin) stageSign s).order.length)
    (acc : z.Om → SweepAccM z.H.L (sched (privFam z.I) (aPass3 k.Cin) stageSign s).nT) :
    ω ∉ alarmAt (privFam z.I) (aPass3 k.Cin) stageSign s j hj acc := by
  intro h
  have hm := (Finset.mem_filter.1 h).2
  have hw := alarmWit_of_mem hm
  have hl := alarmM_late hm
  obtain ⟨y, -, hev⟩ := hw.event (f := fullOmegaFlips ω) (fullEmb_readsTrueFlips _ ω)
    (alarmRad_le z.I s _ false k.hχ) (le_refl _)
  have t1 := z.H.clock_pos (s.val + 1)
  have hlate : (z.H.clock (s.val + 1)) ^ Freedman.aPar < z.H.lam :=
    lt_of_le_of_lt (Real.rpow_le_rpow t1.le (clock_step_le z.H s.val) (by unfold Freedman.aPar; norm_num)) hl.1
  have hω' : ω ∉ badEv (coreOfRun (R.inp z) (R.geo z)) j₀ (max r 1) := fun h' =>
    hω (badEv_anti _ j₀ (le_max_left r 1) h')
  obtain ⟨-, f2, -⟩ := good_facts (coreOfRun (R.inp z) (R.geo z)) (le_max_right r 1) hω'
  have hC : (coreOfRun (R.inp z) (R.geo z)).sw.C_chi = k.KS.C_chi := rfl
  refine (f2 s hs y).2.1 ⟨hlate, ?_⟩
  rw [hC]
  exact hev

/-! ## Inner failures at one energy -/

/-- The number of tiles of a sweep (as `order_le` of `MsdTileStage`). -/
lemma order_le' (z : Hz k) (A_pass : ℝ) (signOf : GlobalStageState z.H.L → Torus3D z.H.L → Bool) (s : Fin z.H.m) :
    (sched (privFam z.I) A_pass signOf s).order.length ≤ Fintype.card (Torus3D z.H.L) := by
  classical
  have h1 : (sched (privFam z.I) A_pass signOf s).order.length ≤ (sched (privFam z.I) A_pass signOf s).nT := by
    have := (sched_valid (privFam z.I) A_pass signOf s).order_nodup.length_le_card
    rwa [Fintype.card_fin] at this
  refine h1.trans ?_
  have hne : ∀ i : Fin (z.I.grid s).nT, ∃ x, x ∈ (z.I.cfg s i false).Q_tile := fun i => by
    have h2 := z.I.one_le_numSlots s i false
    exact ⟨_, List.mem_toFinset.2 (List.getElem_mem (show 0 < (z.I.cfg s i false).slotList.length from h2))⟩
  choose f hf using hne
  have hinj : Function.Injective f := fun i j h => by
    by_contra hij
    exact disjoint_left.1 (tile_disjoint z.I s hij) (hf i) (h ▸ hf j)
  have := Fintype.card_le_of_injective f hinj
  rwa [Fintype.card_fin] at this


/-- The exceptional energies of the failure bound: the cuts of the run with empty failure events, and the cuts of the rows. -/
def badU (R : Rows k) (z : Hz k) (ω : z.Om) : Finset ℝ :=
  bad3 (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.hDag z) ω ∪ R.bad z ω

/-- The finite set of energies of `failR_prob`. -/
def offU (R : Rows k) (z : Hz k) : Finset ℝ := offSet (RL3 z (R.T z)) (badU R z)

/-- **One inner failure of the run at a fixed energy.** -/
theorem failR_prob (R : Rows k) (z : Hz k) (n : ℕ) (hn : n + 1 ≤ z.H.m) {E : ℝ} (hE : E ∈ Set.Ioo z.P.u z.P.v)
    (hoff : E ∉ offU R z) (hcuts : ∀ ω, E ∉ ((runR R z ω (n + 1) hn).cuts : Set ℝ)) (j : ℕ)
    (hj : j < (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order.length) :
    (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)).eventProb
        (failAt (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩ j hj
          (runAcc3 (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z) n hn E j)) ≤
      Real.exp (-k.KS.c_fail * (z.H.clock (n + 1)) ^ (-k.KS.γ_fail)) := by
  have V := fun ω => run_stageView (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z)
    ω n hn hE (hcuts ω)
  have hpin := fun ω => Pin.exAt (s := ⟨n, hn⟩) (V ω).buf.2.rest.2 hE (mem_execCuts_of_prev (V ω).off)
  have hsnd : ExSoundRow z (R.T z) (badU R z) := fun ω s E hE hn' =>
    exSound3 (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.hDag z) ω s E hE
      (fun h => hn' (Finset.mem_union_left _ h))
  have htr : TrialRow z (R.T z) (badU R z) := fun ω s E hE hn' =>
    R.hTrial z ω s E hE (fun h => hn' (Finset.mem_union_right _ h))
  exact failAt_prob (schedRunLocOK _ _ _ _ (R.hLocal z).ok z.S0) (fun _ _ => rfl)
    (fun ω E hE hn' => (sched_start0 (privFam z.I) (aPass3 k.Cin) k.B0 k.C₅ (R.T z) z.S0 ω).1 E hE
      fun h => hn' (Finset.mem_union_left _ (init_sub_bad3 _ _ _ _ _ _ (R.hDag z) ω h))) hsnd htr hE hoff
    (runAcc3 (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z) n hn E j) j hj
    (fun ω => congrArg (fun x => prefixAccM (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩) ω
      (sweepDec ((RL3 z (R.T z)).sweep ⟨n, hn⟩) z.P.u z.P.v ω (runPair (RL3 z (R.T z)) z.P.u z.P.v ω n) E) x j) (hpin ω))

open Classical in
/-- **The event `Num(E)`**: an inner failure without alarm of some first trial of a stage from `j₀` on, at the energy `E`. -/
def numEv (R : Rows k) (z : Hz k) (E : ℝ) (j₀ : ℕ) : Finset z.Om :=
  (univ.filter fun s : Fin z.H.m => j₀ ≤ s.val).biUnion fun s =>
    univ.biUnion fun j : Fin (sched (privFam z.I) (aPass3 k.Cin) stageSign s).order.length =>
      failAt (privFam z.I) (aPass3 k.Cin) stageSign s j.val j.isLt
        (runAcc3 (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z) s.val s.isLt E j.val)

/-- **The probability of `Num(E)`**: at most `m N exp (-c_fail t_{j₀} ^ (-γ_fail))`. -/
theorem numEv_prob (R : Rows k) (z : Hz k) {E : ℝ} (hE : E ∈ Set.Ioo z.P.u z.P.v) (hoff : E ∉ offU R z)
    (hcuts : ∀ ω n (hn : n ≤ z.H.m), E ∉ ((runR R z ω n hn).cuts : Set ℝ)) (j₀ : ℕ) :
    (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)).eventProb (numEv R z E j₀) ≤
      (z.H.m : ℝ) * (Fintype.card (Torus3D z.H.L) : ℝ) * Real.exp (-k.KS.c_fail * (z.H.clock j₀) ^ (-k.KS.γ_fail)) := by
  classical
  set Pr := fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)
  set e := Real.exp (-k.KS.c_fail * (z.H.clock j₀) ^ (-k.KS.γ_fail)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hone : ∀ s : Fin z.H.m, j₀ ≤ s.val → ∀ j : Fin (sched (privFam z.I) (aPass3 k.Cin) stageSign s).order.length,
      Pr.eventProb (failAt (privFam z.I) (aPass3 k.Cin) stageSign s j.val j.isLt
        (runAcc3 (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z) s.val s.isLt E j.val))
        ≤ e := by
    intro s hs j
    refine (failR_prob R z s.val s.isLt hE hoff (fun ω => hcuts ω _ _) j.val j.isLt).trans ?_
    rw [he]
    refine Real.exp_le_exp.2 ?_
    have hc := k.KS.hc_pos
    have hγ := k.KS.hγ_pos
    have h1 : z.H.clock (s.val + 1) ≤ z.H.clock j₀ := by
      rw [clock_eq_clock0_mul_pow z.P z.H (s.val + 1), clock_eq_clock0_mul_pow z.P z.H j₀]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one z.P.hq0.le z.P.hq_lt1.le (by omega)) (z.H.clock_pos 0).le
    have h2 : (z.H.clock j₀) ^ (-k.KS.γ_fail) ≤ (z.H.clock (s.val + 1)) ^ (-k.KS.γ_fail) :=
      Real.rpow_le_rpow_of_nonpos (z.H.clock_pos _) h1 (by linarith)
    nlinarith
  unfold numEv
  refine (Replay.FiniteProductSpace.eventProb_biUnion_le _ _ _).trans ?_
  have h1 : ∀ s ∈ univ.filter fun s : Fin z.H.m => j₀ ≤ s.val,
      Pr.eventProb (univ.biUnion fun j : Fin (sched (privFam z.I) (aPass3 k.Cin) stageSign s).order.length =>
        failAt (privFam z.I) (aPass3 k.Cin) stageSign s j.val j.isLt
          (runAcc3 (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z) s.val s.isLt E j.val))
        ≤ (Fintype.card (Torus3D z.H.L) : ℝ) * e := by
    intro s hs
    refine (Replay.FiniteProductSpace.eventProb_biUnion_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hone s (Finset.mem_filter.1 hs).2 j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast order_le' z (aPass3 k.Cin) stageSign s) he0
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) he0)
  have := Finset.card_filter_le (univ : Finset (Fin z.H.m)) fun s : Fin z.H.m => j₀ ≤ s.val
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

/-! ## The run is alive to the end -/

lemma mem_numEv (R : Rows k) (z : Hz k) {E : ℝ} {j₀ : ℕ} {ω : z.Om} (s : Fin z.H.m) (hs : j₀ ≤ s.val) (j : ℕ)
    (hj : j < (sched (privFam z.I) (aPass3 k.Cin) stageSign s).order.length)
    (h : ω ∈ failAt (privFam z.I) (aPass3 k.Cin) stageSign s j hj
      (runAcc3 (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z) s.val s.isLt E j)) :
    ω ∈ numEv R z E j₀ := by
  simp only [numEv, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨s, hs, ⟨j, hj⟩, h⟩

/-- The state of `stR` before the end. -/
lemma stR_eq (R : Rows k) (z : Hz k) (E : ℝ) {n : ℕ} (hn : n ≤ z.H.m) (ω : z.Om) :
    stR R z E n ω = (runR R z ω n hn).state E := by
  unfold stR
  have key : ∀ n' (hn' : n' ≤ z.H.m), n' = n → (runR R z ω n' hn').state E = (runR R z ω n hn).state E := by
    rintro n' hn' rfl; rfl
  exact key _ _ (min_eq_left hn)

/-- `repairedRun` is the run of the rows. -/
lemma repaired_eq (R : Rows k) (z : Hz k) (ω : z.Om) (n : ℕ) (hn : n ≤ z.H.m) :
    repairedRun z.P z.H z.S0 (R.inp z) ω n hn = (runR R z ω n hn).toStageExecAcc :=
  fin3_eq (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z) (R.hDag z).mid ω n hn

/-- **Alive at the last boundary**, off the bad event and off `Num(E)`. -/
theorem alive_of_good (R : Rows k) (z : Hz k) {j₀ r : ℕ} {E : ℝ} {ω : z.Om}
    (hgood : ∀ n (hn : n ≤ z.H.m), j₀ ≤ n → E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω n hn).cuts : Set ℝ) →
      ((repairedRun z.P z.H z.S0 (R.inp z) ω n hn).state E).pendingSet = ∅)
    (hcuts : ∀ n (hn : n ≤ z.H.m), E ∉ ((runR R z ω n hn).cuts : Set ℝ))
    (hω : ω ∉ badEv (coreOfRun (R.inp z) (R.geo z)) j₀ r) (hnum : ω ∉ numEv R z E j₀) :
    ω ∈ Al R z E j₀ z.H.m := by
  classical
  unfold Al
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi hiM => ?_, fun i hi hji him j hj hb => ?_⟩
  · rw [stR_eq R z E hiM ω]
    have h := hgood i hiM hi (by rw [repaired_eq]; exact hcuts i hiM)
    rw [repaired_eq] at h
    exact h
  · unfold badR badAt at hb
    rcases Finset.mem_union.1 hb with h | h
    · exact not_alarmAt R z hω ⟨i, hi⟩ hji j hj _ h
    · exact hnum (mem_numEv R z ⟨i, hi⟩ hji j hj h)

end

end Anderson3D.MomRun.ThmA
