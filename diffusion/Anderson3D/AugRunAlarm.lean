import Anderson3D.AugRunViolRun
import Anderson3D.GapCGlueBirth

/-!
# The spatial alarm of the first trials, and the full exceptional event of a tile

* `alarmM_late`: the alarm needs a late stage and `1 ≤ s`. At every other stage the event `alarmM` is empty, for every
  entering state (`alarmM_early`). So no replacement of the bound is needed at early stages.
* `exists_alarmAt_prob`: for a first trial of the schedule, whatever the entering state is as a function of the sample,
  the alarm has probability at most `C t^100`. The threshold for the clock depends on `q` and the cap `B` only, and
  `C = schedC B`. The bound is not conditional.
* `badAt`: alarm or inner failure of the first trial at one position. `badAt_prob`: its probability, not conditional.
* `runViol_subset_badAt`, `runAccept_of_not_badAt`: off `badAt` the first trial at the state of `Dens.run3` has only good
  prefixes, and it is the committed one.
* `runBad_prob`: the bound for `Dens.run3`.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.Multiscale Anderson3D.GapBIn
open Anderson3D.OrdinaryTile.GapARetry Anderson3D.GapALegal
open Anderson3D.Buf0 Anderson3D.Stage0Discharge Anderson3D.GapCLegal Anderson3D.GapC.Geo
open Anderson3D.GapCGlue Anderson3D.GapLoc Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open AndersonTools

noncomputable section

section Tile

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {A : ℝ}
  {st0 : GlobalStageState H.L} {m : Torus3D H.L → ℝ} {σ : Torus3D H.L → Bool}

/-- An alarm of the stopped run has a witness, which does not depend on the entering state. -/
theorem alarmWit_of_mem {ω : TileOmega P H T} (h : ω ∈ alarmM T st0 m σ A) : AlarmWit T ω :=
  alarmWit_of_freeM T st0 m σ A _ ω (alarm_free_of_prefix T st0 m σ A ω _ (Finset.mem_filter.1 h).2)

/-- **The alarm occurs at late stages only.** -/
theorem alarmM_late {ω : TileOmega P H T} (h : ω ∈ alarmM T st0 m σ A) :
    (H.clock s) ^ Freedman.aPar < H.lam ∧ 1 ≤ s := by
  obtain ⟨h1, h2, -⟩ := alarmWit_of_mem h
  unfold TileConfig.isLate TileConfig.t at h1
  exact ⟨of_decide_eq_true h1, h2⟩

/-- **No alarm at early stages**, for every entering state. -/
theorem alarmM_early (h : H.lam ≤ (H.clock s) ^ Freedman.aPar ∨ s = 0) : alarmM T st0 m σ A = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun ω hω => ?_
  obtain ⟨h1, h2⟩ := alarmM_late hω
  rcases h with h | h
  · exact absurd h1 (not_lt.2 h)
  · omega

end Tile

/-- From a bound on every atom of a partition to a bound on the whole space. -/
theorem eventProb_le_of_atoms {Coord : Type*} [Fintype Coord] [DecidableEq Coord] {Val : Coord → Type*}
    [∀ i, Fintype (Val i)] [∀ i, DecidableEq (Val i)] (P : Replay.FiniteProductSpace Coord Val)
    (A : ((i : Coord) → Val i) → Finset ((i : Coord) → Val i)) (hself : ∀ ω, ω ∈ A ω)
    (hA : ∀ ω, ∀ ω' ∈ A ω, A ω' = A ω) (F : Finset ((i : Coord) → Val i)) {b : ℝ}
    (hb : ∀ ω, P.eventProb (A ω ∩ F) ≤ b * P.eventProb (A ω)) : P.eventProb F ≤ b := by
  classical
  have hfib : ∀ G : Finset ((i : Coord) → Val i), P.eventProb G =
      ∑ a ∈ Finset.univ.image A, P.eventProb (a ∩ G) := by
    intro G
    unfold Replay.FiniteProductSpace.eventProb
    rw [← Finset.sum_fiberwise_of_maps_to (s := G) (t := Finset.univ.image A) (g := A)
      fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr ?_ fun _ _ => rfl
    obtain ⟨ω₀, -, rfl⟩ := Finset.mem_image.1 ha
    ext ω
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2 ▸ hself ω, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, hA _ _ h1⟩
  have h1 : P.eventProb Finset.univ = 1 := P.sum_prob_eq_one
  rw [hfib F]
  calc ∑ a ∈ Finset.univ.image A, P.eventProb (a ∩ F)
      ≤ ∑ a ∈ Finset.univ.image A, b * P.eventProb (a ∩ Finset.univ) := by
        refine Finset.sum_le_sum fun a ha => ?_
        obtain ⟨ω₀, -, rfl⟩ := Finset.mem_image.1 ha
        rw [Finset.inter_univ]
        exact hb ω₀
    _ = b := by rw [← Finset.mul_sum, ← hfib Finset.univ, h1, mul_one]

section Event

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H}
  {pSite : PrivCoord → Torus3D H.L}

open Classical in
/-- **Spatial alarm** in the first trial at position `j`, for the accumulators `acc`. -/
def alarmAt (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
    (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length)
    (acc : FullOmega H.L H.m PrivCoord PrivVal → SweepAccM H.L (sched F A_pass signOf s).nT) :
    Finset (FullOmega H.L H.m PrivCoord PrivVal) :=
  Finset.univ.filter fun ω =>
    (sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω ∈
      alarmM ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) (acc ω).st (acc ω).mass
        (signOf (acc ω).st) A_pass

open Classical in
/-- **Inner numerical failure** of the first trial at position `j`. -/
def failAt (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
    (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length)
    (acc : FullOmega H.L H.m PrivCoord PrivVal → SweepAccM H.L (sched F A_pass signOf s).nT) :
    Finset (FullOmega H.L H.m PrivCoord PrivVal) :=
  Finset.univ.filter fun ω =>
    (sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω ∈
      trialFailM ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) (acc ω).st (acc ω).mass
        (signOf (acc ω).st) A_pass

open Classical in
/-- **The exceptional event of a first trial**: alarm or inner failure. -/
def badAt (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
    (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length)
    (acc : FullOmega H.L H.m PrivCoord PrivVal → SweepAccM H.L (sched F A_pass signOf s).nT) :
    Finset (FullOmega H.L H.m PrivCoord PrivVal) :=
  alarmAt F A_pass signOf s j hj acc ∪ failAt F A_pass signOf s j hj acc

/-- **The alarm bound**, not conditional, for every dependence of the entering state on the sample, at every stage.
The threshold is chosen after `q` and the cap only. -/
theorem exists_alarmAt_prob (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (B : ℕ) (hB : Freedman.BPar ≤ B) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P), P.q = q → H.clock 0 ≤ t₀ →
      ∀ {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type}
        [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
        {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H}
        {pSite : PrivCoord → Torus3D H.L} (F : SeedFam P_priv I pSite) (A_pass : ℝ)
        (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m) (j : ℕ)
        (hj : j < (sched F A_pass signOf s).order.length)
        (acc : FullOmega H.L H.m PrivCoord PrivVal → SweepAccM H.L (sched F A_pass signOf s).nT), I.B = B →
        (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
          (alarmAt F A_pass signOf s j hj acc) ≤ schedC B * (H.clock s.val) ^ (100 : ℝ) := by
  classical
  have hC : (1 : ℝ) ≤ 6 * ((B : ℝ) + 1) := by linarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ B)]
  obtain ⟨t₀, h0, -, h⟩ := spatialCountAlarm_prob_le_exp_neg_P hq0 hq1 hC
  refine ⟨t₀, h0, ?_⟩
  intro P H hq ht PrivCoord _ _ PrivVal _ _ P_priv I pSite F A_pass signOf s j hj acc hIB
  subst hIB
  have t0 := H.clock_pos s.val
  have t1 := H.clock_pos (s.val + 1)
  have hS := one_le_schedC I.B
  by_cases hl : (H.clock s.val) ^ Freedman.aPar < H.lam ∧ 1 ≤ s.val
  swap
  · have hemp : alarmAt F A_pass signOf s j hj acc = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun ω hω => hl ?_
      exact alarmM_late (Finset.mem_filter.1 hω).2
    rw [hemp]
    have h1 : (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb ∅ = 0 := by
      simp [Replay.FiniteProductSpace.eventProb]
    rw [h1]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg t0.le _)
  set c := (sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j] with hc
  set R := Nat.ceil (6 * ((I.B : ℝ) + 1) * (H.clock (s.val + 1)) ^ (-Freedman.chiPar)) with hR
  have hle := clock_step_le H s.val
  have hlate : (H.clock (s.val + 1)) ^ Freedman.aPar < H.lam :=
    lt_of_le_of_lt (Real.rpow_le_rpow t1.le hle (by unfold Freedman.aPar; norm_num)) hl.1
  have hsub : alarmAt F A_pass signOf s j hj acc ⊆
      c.Q_test.biUnion fun y => liftFlipEvent (spatialCountAlarmFlipEvent H.L H.m (s.val + 1) R y) := by
    intro ω hω
    have hw := alarmWit_of_mem (Finset.mem_filter.1 hω).2
    obtain ⟨y, hy, hev⟩ := hw.event (f := fullOmegaFlips ω) (fullEmb_readsTrueFlips _ ω)
      (alarmRad_le I s _ false le_rfl) hB
    exact Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_filter.2 ⟨Finset.mem_univ _, hev⟩⟩
  have hcard : (c.Q_test.card : ℝ) ≤ schedC I.B * (H.clock s.val) ^ (-20 : ℝ) := c.hQtest_card
  have hP : (120 : ℝ) ≤ Freedman.PPar := by
    unfold Freedman.PPar Freedman.AtailPar Freedman.alphaPar Freedman.nuPar Freedman.K0Par; norm_num
  have hone : ∀ y : Torus3D H.L, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
      (liftFlipEvent (spatialCountAlarmFlipEvent H.L H.m (s.val + 1) R y)) ≤ (H.clock s.val) ^ (120 : ℝ) := by
    intro y
    rw [fullProductSpace_liftFlip_eventProb]
    refine (h P H hq ht (Nat.le_add_left 1 s.val) hlate y).trans ?_
    rw [exp_neg_mul_zClock]
    exact (Real.rpow_le_rpow_of_exponent_ge t1 (H.clock_le_one _) hP).trans
      (Real.rpow_le_rpow t1.le hle (by norm_num))
  refine (Replay.FiniteProductSpace.eventProb_mono _ hsub).trans
    ((Replay.FiniteProductSpace.eventProb_biUnion_le _ _ _).trans
      ((Finset.sum_le_sum fun y _ => hone y).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg t0.le _)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add t0]
  norm_num

variable {F : SeedFam P_priv I pSite} {A_pass : ℝ}
  {signOf : GlobalStageState H.L → Torus3D H.L → Bool} {D : RunLoc fun s : Fin H.m => sched F A_pass signOf s}
  {e1 e2 : ResetFun H} {S0 : ℝ → GlobalStageState H.L} {bad : FullOmega H.L H.m PrivCoord PrivVal → Finset ℝ}

/-- **Inner failures along the exact run**, conditional on the history cylinder of the tile. -/
theorem failAt_cond_prob (hD : RunLocOK D P.u P.v) (hη : ∀ s ω, (D.clear s).η ω = fullOmegaTrueSign ω)
    (h0 : ∀ ω, ∀ E ∈ Set.Ioo P.u P.v, E ∉ bad ω → HasRec (S0 E) (fun x => ⟨eraseExact (D.r0 E x), 1, false⟩))
    (hsnd : ExSound D e1 e2 S0 bad) {b : Fin H.m → ℝ} (hb : TrialFailBound D e1 e2 S0 bad b) {s : Fin H.m}
    {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v) (hoff : E ∉ offSet D bad)
    (acc : FullOmega H.L H.m PrivCoord PrivVal → SweepAccM H.L (sched F A_pass signOf s).nT) (j : ℕ)
    (hj : j < (sched F A_pass signOf s).order.length)
    (hacc : ∀ ω, acc ω = prefixAccM (sched F A_pass signOf s) ω
      (sweepDec (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) E) (exAt D e1 e2 S0 E s ω) j)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (tileAtom D e1 e2 S0 s (sched F A_pass signOf s).order[j] E ω ∩ failAt F A_pass signOf s j hj acc) ≤
      b s * (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (tileAtom D e1 e2 S0 s (sched F A_pass signOf s).order[j] E ω) := by
  refine le_trans (Replay.FiniteProductSpace.eventProb_mono _ (Finset.inter_subset_inter_left fun ω' hω => ?_))
    (tileFail_le hD hη h0 hsnd hb (sched F A_pass signOf s).order[j] hE hoff ω)
  have h3 := (Finset.mem_filter.1 hω).2
  have hidx : (sched F A_pass signOf s).order.idxOf (sched F A_pass signOf s).order[j] = j :=
    (sched_valid F A_pass signOf s).order_nodup.idxOf_getElem j hj
  have h4 : ∀ j', j' = j → ω' ∈ posFail F A_pass signOf s (D.sweep s) P.u P.v (exAt D e1 e2 S0 E s)
      (fun ω => runPair D P.u P.v ω s.val) E j' (sched F A_pass signOf s).order[j] := by
    rintro _ rfl
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [hacc ω'] at h3
    exact h3
  exact h4 _ hidx

/-- The same bound, not conditional. -/
theorem failAt_prob (hD : RunLocOK D P.u P.v) (hη : ∀ s ω, (D.clear s).η ω = fullOmegaTrueSign ω)
    (h0 : ∀ ω, ∀ E ∈ Set.Ioo P.u P.v, E ∉ bad ω → HasRec (S0 E) (fun x => ⟨eraseExact (D.r0 E x), 1, false⟩))
    (hsnd : ExSound D e1 e2 S0 bad) {b : Fin H.m → ℝ} (hb : TrialFailBound D e1 e2 S0 bad b) {s : Fin H.m}
    {E : ℝ} (hE : E ∈ Set.Ioo P.u P.v) (hoff : E ∉ offSet D bad)
    (acc : FullOmega H.L H.m PrivCoord PrivVal → SweepAccM H.L (sched F A_pass signOf s).nT) (j : ℕ)
    (hj : j < (sched F A_pass signOf s).order.length)
    (hacc : ∀ ω, acc ω = prefixAccM (sched F A_pass signOf s) ω
      (sweepDec (D.sweep s) P.u P.v ω (runPair D P.u P.v ω s.val) E) (exAt D e1 e2 S0 E s ω) j) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (failAt F A_pass signOf s j hj acc) ≤ b s :=
  eventProb_le_of_atoms _ (fun ω => tileAtom D e1 e2 S0 s (sched F A_pass signOf s).order[j] E ω)
    (fun ω => self_mem_histCyl ω _) (fun _ _ h => (tileAtom_const hD hη h0 hE hoff h).2) _
    (failAt_cond_prob hD hη h0 hsnd hb hE hoff acc j hj hacc)

end Event

section Run

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb} {z : Hz k} {T : StoredData z.I}

/-- **Row: the alarm bound** at every stage and position of the schedule of a horizon. -/
def AlarmRow (z : Hz k) : Prop :=
  ∀ (s : Fin z.H.m) (j : ℕ) (hj : j < (sched (privFam z.I) (aPass3 k.Cin) stageSign s).order.length)
    (acc : z.Om → SweepAccM z.H.L (sched (privFam z.I) (aPass3 k.Cin) stageSign s).nT),
    (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)).eventProb
      (alarmAt (privFam z.I) (aPass3 k.Cin) stageSign s j hj acc) ≤
        schedC Freedman.BPar * (z.H.clock s.val) ^ (100 : ℝ)

/-- `AlarmRow` holds below one clock, chosen after `q`. -/
theorem exists_alarmRow (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ k : Consts3 ha hab hb, k.q = q → ∀ z : Hz k, z.H.clock 0 ≤ t₀ → AlarmRow z := by
  obtain ⟨t₀, h0, h⟩ := exists_alarmAt_prob q hq0 hq1 Freedman.BPar le_rfl
  exact ⟨t₀, h0, fun k eq z ht s j hj acc => h z.P z.H eq ht (privFam z.I) _ _ s j hj acc rfl⟩

variable (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
  (h4 : JoinRow z T) (h5 : SecondNearRow z T) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS)

/-- **Violations of `Dens.run3` lie in `badAt`.** The full event `violM`, an alarm included. -/
theorem runViol_subset_badAt (hcap : EntryCapRow z T) (hCin : 0 ≤ k.Cin) (n : ℕ) (hn : n + 1 ≤ z.H.m) {E : ℝ}
    (hE : E ∈ Ioo z.P.u z.P.v) {ω : z.Om}
    (hcuts : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ)) (j : ℕ)
    (hj : j < (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order.length)
    (hω : ω ∉ badAt (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩ j hj (runAcc3 L h1 h2 h3 h4 h5 G n hn E j)) :
    (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).seed
        (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order[j] ω ∉
      violM ((sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).cfg
          (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order[j])
        (runAcc3 L h1 h2 h3 h4 h5 G n hn E j ω).st (runAcc3 L h1 h2 h3 h4 h5 G n hn E j ω).mass
        (stageSign (runAcc3 L h1 h2 h3 h4 h5 G n hn E j ω).st) (aPass3 k.Cin) := by
  intro hv
  have V := run_stageView L h1 h2 h3 h4 h5 G ω n hn hE hcuts
  have hc := hcap ω ⟨n, hn⟩ _ _ V.buf E hE V.off j hj
    (soundBefore_rows h1 h2 ω ⟨n, hn⟩ _ _ V.buf E hE V.off j)
  refine hω ?_
  rcases Finset.mem_union.1 (violM_subset (zero_lt_one.trans_le (aPass3_ge_one hCin)) hc hv) with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

/-- **Off `badAt` the first trial is the committed one.** -/
theorem runAccept_of_not_badAt (n : ℕ) (hn : n + 1 ≤ z.H.m) {E : ℝ}
    (hE : E ∈ Ioo z.P.u z.P.v) {ω : z.Om}
    (hcuts : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ)) (j : ℕ)
    (hj : j < (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order.length)
    (hω : ω ∉ badAt (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩ j hj (runAcc3 L h1 h2 h3 h4 h5 G n hn E j)) :
    (sweepDec ((RL3 z T).sweep ⟨n, hn⟩) z.P.u z.P.v ω (runPair (RL3 z T) z.P.u z.P.v ω n) E
      (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order[j]).accept = true := by
  classical
  have V := run_stageView L h1 h2 h3 h4 h5 G ω n hn hE hcuts
  have hs := soundBefore_rows h1 h2 ω ⟨n, hn⟩ _ _ V.buf E hE V.off (j + 1)
  by_contra hacc
  refine hω ?_
  rcases (hs j hj (Nat.lt_succ_self j)).1.reject_event (by simpa using hacc) with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

/-- **The exceptional event of a first trial of `Dens.run3`**: its probability, not conditional, at every stage. -/
theorem runBad_prob (hal : AlarmRow z) {bad : z.Om → Finset ℝ} (hbad : ∀ ω, z.S0.initCuts ⊆ bad ω)
    (hsnd : ExSoundRow z T bad) (htr : TrialRow z T bad) (n : ℕ) (hn : n + 1 ≤ z.H.m) {E : ℝ}
    (hE : E ∈ Ioo z.P.u z.P.v) (hoff : E ∉ offSet (RL3 z T) bad)
    (hcuts : ∀ ω, E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ)) (j : ℕ)
    (hj : j < (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order.length) :
    (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)).eventProb
        (badAt (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩ j hj (runAcc3 L h1 h2 h3 h4 h5 G n hn E j)) ≤
      schedC Freedman.BPar * (z.H.clock n) ^ (100 : ℝ) +
        Real.exp (-k.KS.c_fail * (z.H.clock (n + 1)) ^ (-k.KS.γ_fail)) := by
  have V := fun ω => run_stageView L h1 h2 h3 h4 h5 G ω n hn hE (hcuts ω)
  have hpin := fun ω => Pin.exAt (s := ⟨n, hn⟩) (V ω).buf.2.rest.2 hE (mem_execCuts_of_prev (V ω).off)
  refine (GapAPass.eventProb_union_le' _ _ _).trans (add_le_add (hal ⟨n, hn⟩ j hj _) ?_)
  exact failAt_prob (schedRunLocOK _ _ _ _ L.ok z.S0) (fun _ _ => rfl)
    (fun ω E hE hn => (sched_start0 (privFam z.I) (aPass3 k.Cin) k.B0 k.C₅ T z.S0 ω).1 E hE
      fun h => hn (hbad ω h)) hsnd htr hE hoff (runAcc3 L h1 h2 h3 h4 h5 G n hn E j) j hj
    (fun ω => congrArg (fun x => prefixAccM (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩) ω
      (sweepDec ((RL3 z T).sweep ⟨n, hn⟩) z.P.u z.P.v ω (runPair (RL3 z T) z.P.u z.P.v ω n) E) x j) (hpin ω))

end Run

end

end Anderson3D.AugSweep
