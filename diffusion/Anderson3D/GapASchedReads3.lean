import Anderson3D.GapASchedReads2
import Anderson3D.GapACondRun
import Anderson3D.HeatProcessExec2

/-!
# Part A, concrete schedule 10: the conditional tile law on the run

* `eventProb_le_of_atoms`: a bound on every atom of a partition gives the bound on a union of atoms.
* `EntryConst`: the entering state at the energy `E`, the stored data and the reads of the earlier
  stages are constant on the cylinders of those reads.
* `posFail`: samples whose own run up to position `j` is followed by a numerical failure of the first
  trial at `j`.  `posFail_cyl_le`: conditional bound on a history cylinder; `posFail_le`: bound on any
  event which is a union of history cylinders.  The state before the tile and all decisions are those
  of the sample itself.
* `sched_seedDiff`: samples which differ in later flips only have seeds which differ in later flips only.
* `trueSignReads`: all coordinates of the true signs of a set of sites.
-/

namespace Anderson3D.GapA.Sched

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapAProb Anderson3D.GapA.Exec Anderson3D.OrdinaryTile.GapACond Anderson3D.GapLoc
open AndersonTools

noncomputable section

/-! ## 1. Partitions -/

/-- If `at' ω` is the atom of `ω`, `G` is a union of atoms and `Fl` has conditional probability at
most `b` on every atom of `G`, then `P(G ∩ Fl) ≤ b P(G)`. -/
theorem eventProb_le_of_atoms {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (Q : Replay.FiniteProductSpace ι V)
    (at' : ((i : ι) → V i) → Finset ((i : ι) → V i)) (hself : ∀ ω, ω ∈ at' ω)
    (G Fl : Finset ((i : ι) → V i)) (hat : ∀ ω ∈ G, ∀ ω' ∈ at' ω, at' ω' = at' ω)
    (hG : ∀ ω ∈ G, at' ω ⊆ G) {b : ℝ}
    (hb : ∀ ω ∈ G, Q.eventProb (at' ω ∩ Fl) ≤ b * Q.eventProb (at' ω)) :
    Q.eventProb (G ∩ Fl) ≤ b * Q.eventProb G := by
  have hsum : ∀ X : Finset ((i : ι) → V i), Q.eventProb (G ∩ X) =
      ∑ a ∈ G.image at', Q.eventProb (a ∩ X) := by
    intro X
    unfold Replay.FiniteProductSpace.eventProb
    rw [← Finset.sum_fiberwise_of_maps_to (s := G ∩ X) (t := G.image at') (g := at')
      fun ω hω => Finset.mem_image_of_mem _ (Finset.mem_inter.1 hω).1]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr ?_ fun _ _ => rfl
    obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 ha
    ext ω
    rw [Finset.mem_filter, Finset.mem_inter, Finset.mem_inter]
    constructor
    · rintro ⟨⟨_, hX⟩, h⟩
      exact ⟨h ▸ hself ω, hX⟩
    · rintro ⟨h, hX⟩
      exact ⟨⟨hG η hη h, hX⟩, hat η hη ω h⟩
  have h1 := hsum Finset.univ
  simp only [Finset.inter_univ] at h1
  rw [hsum Fl, h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  obtain ⟨η, hη, rfl⟩ := Finset.mem_image.1 ha
  exact hb η hη

/-! ## 2. Reads of a prefix -/

/-- `sweep_reads`, using the alarms of the prefix only. -/
theorem sweep_reads_prefix {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {s : ℕ}
    (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k) (st0 : GlobalStageState H.L)
    (hU : ∀ k, (sch.cfg k).U_phys ⊆ (sch.cfg k).Q_test) {j : ℕ} (hj : j ≤ sch.order.length)
    (hal : ∀ i (hi : i < sch.order.length), i < j → (d sch.order[i]).accept = true →
      (mainEndM sch ω (prefixAccM sch ω d st0 i) sch.order[i]).spatialAlarm = false)
    (i : ℕ) (hi : i < sch.order.length) (hij : i < j)
    (x : {x // x ∈ (sch.cfg sch.order[i]).U_phys}) (r : Fin (H.m - s))
    (hr : TileCoord.phys x r ∈ (mainEndM sch ω (prefixAccM sch ω d st0 i) sch.order[i]).readCoords) :
    x.1 ∉ (prefixAccM sch ω d st0 j).st.activeSet \ (prefixAccM sch ω d st0 j).st.pendingSet ∨
      (r.val = 0 ∧ x.1 ∈ (sch.cfg sch.order[i]).Q_tile ∧
        ¬ LateRev (sch.cfg sch.order[i]) (sch.seed sch.order[i] ω) x.1) := by
  rw [← inel_iff]
  suffices h : Inel (prefixAccM sch ω d st0 (i + 1)).st x.1 ∨
      (r.val = 0 ∧ x.1 ∈ (sch.cfg sch.order[i]).Q_tile ∧
        ¬ LateRev (sch.cfg sch.order[i]) (sch.seed sch.order[i] ω) x.1) from
    h.imp_left (inel_prefixAccM sch ω d st0 (by omega) hj)
  rw [prefixAccM_succ sch ω d st0 i hi]
  cases ha : (d sch.order[i]).accept
  · left
    rcases (tileStepM_cases sch ω (prefixAccM sch ω d st0 i) sch.order[i] (d sch.order[i])).2.2.2 with
      ⟨h, _⟩ | ⟨_, _, _, _, ω', hKP⟩
    · rw [ha] at h; cases h
    · exact hKP.inel (inel_rollbackM sch _ _ (Or.inr (hU _ x.2)))
  · rw [tileStepM_accept sch ω _ _ _ ha]
    have hend := runTileFreeM_end (sch.cfg sch.order[i]) (prefixAccM sch ω d st0 i).st
      (prefixAccM sch ω d st0 i).mass (sch.signOf (prefixAccM sch ω d st0 i).st) sch.A_pass
      (sch.seed sch.order[i] ω) (hal i hi hij ha)
    rcases hend.reads_ok x r hr with h | ⟨h0, hs, _, _, hrev⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨h0, List.mem_toFinset.mpr hs, hrev⟩

/-! ## 3. The run of the sample itself -/

section Own

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}

lemma self_mem_histCyl (ω : FullOmega H.L H.m PrivCoord PrivVal)
    (Hs : Finset (FullCoord H.L H.m PrivCoord)) : ω ∈ histCyl ω Hs := mem_histCyl.2 fun _ _ => rfl

/-- **Entering data of a sweep at the energy `E`**: state `st`, stored data `p`, reads `E0` of the
earlier stages, all as functions of the sample.  They are constant on the cylinders of `E0` of the
samples in `Good` (samples for which `E` is off the earlier clearing cuts), and `Good` is a union of such
cylinders. -/
structure EntryConst (Good : FullOmega H.L H.m PrivCoord PrivVal → Prop)
    (st : FullOmega H.L H.m PrivCoord PrivVal → GlobalStageState H.L)
    (p : FullOmega H.L H.m PrivCoord PrivVal →
      (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec))
    (E0 : FullOmega H.L H.m PrivCoord PrivVal → Finset (FullCoord H.L H.m PrivCoord)) (E : ℝ) :
    Prop where
  node : ∀ ω, NodeConst (p ω).1 (p ω).2
  good : ∀ ω, Good ω → ∀ ω' ∈ histCyl ω (E0 ω), Good ω'
  same : ∀ ω, Good ω → ∀ ω' ∈ histCyl ω (E0 ω), SameEntry (st ω) (st ω') (p ω) (p ω') E
  reads : ∀ ω, Good ω → ∀ ω' ∈ histCyl ω (E0 ω), E0 ω' = E0 ω

variable (F : SeedFam P_priv I pSite) (A_pass : ℝ)
  (signOf : GlobalStageState H.L → Torus3D H.L → Bool) (s : Fin H.m)
  (D : SweepLoc (sched F A_pass signOf s)) (u v : ℝ)
  (st : FullOmega H.L H.m PrivCoord PrivVal → GlobalStageState H.L)
  (p : FullOmega H.L H.m PrivCoord PrivVal →
    (Torus3D H.L → Finset ℝ) × (ℝ → Torus3D H.L → SRec))
  (E0 : FullOmega H.L H.m PrivCoord PrivVal → Finset (FullCoord H.L H.m PrivCoord)) (E : ℝ)

/-- Accumulator before position `j` in the sample's own run. -/
def ownAcc (j : ℕ) (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    SweepAccM H.L (sched F A_pass signOf s).nT :=
  prefixAccM (sched F A_pass signOf s) ω (sweepDec D u v ω (p ω) E) (st ω) j

/-- History before position `j` in the sample's own run. -/
def ownHist (j : ℕ) (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    Finset (FullCoord H.L H.m PrivCoord) :=
  runHist F A_pass signOf s ω (sweepDec D u v ω (p ω) E) (st ω) (E0 ω) j

/-- Atom of the sample at position `j`. -/
def ownAtom (j : ℕ) (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    Finset (FullOmega H.L H.m PrivCoord PrivVal) := histCyl ω (ownHist F A_pass signOf s D u v st p E0 E j ω)

/-- **Numerical failure of the first trial of tile `k` at position `j` of the sample's own run.** -/
def posFail (j : ℕ) (k : Fin (sched F A_pass signOf s).nT) :
    Finset (FullOmega H.L H.m PrivCoord PrivVal) :=
  Finset.univ.filter fun ω => (sched F A_pass signOf s).seed k ω ∈
    trialFailM ((sched F A_pass signOf s).cfg k) (ownAcc F A_pass signOf s D u v st p E j ω).st
      (ownAcc F A_pass signOf s D u v st p E j ω).mass
      (signOf (ownAcc F A_pass signOf s D u v st p E j ω).st) A_pass

variable {F A_pass signOf s D st p E0 E} {Good : FullOmega H.L H.m PrivCoord PrivVal → Prop}

section Const

variable (hD : SweepLocOK D) (hent : EntryConst Good st p E0 E)
  (hst : ∀ ω, StoredEq (sched F A_pass signOf s) (SweepAccM.init _ (st ω)) ((p ω).2 E))
  {j : ℕ} {ω ω' : FullOmega H.L H.m PrivCoord PrivVal} (hg : Good ω)
  (hω : ω' ∈ ownAtom F A_pass signOf s D u v st p E0 E j ω)

include hD hent hst hg hω

/-- The state before position `j` is constant on the atom. -/
theorem ownAcc_const (hj : j ≤ (sched F A_pass signOf s).order.length) :
    ownAcc F A_pass signOf s D u v st p E j ω' = ownAcc F A_pass signOf s D u v st p E j ω :=
  (sched_prestate_const hD u v (hent.node ω) (hent.node ω')
    (hent.same ω hg ω' (histCyl_anti (sub_runHist F A_pass signOf s ω _ _ _ _) hω)) (hst ω) hj hω).2.1

/-- The history before position `j` is constant on the atom. -/
theorem ownHist_const :
    ownHist F A_pass signOf s D u v st p E0 E j ω' = ownHist F A_pass signOf s D u v st p E0 E j ω := by
  have h0 := histCyl_anti (sub_runHist F A_pass signOf s ω _ _ _ _) hω
  unfold ownHist
  rw [hent.reads ω hg ω' h0]
  exact runHist_const hD u v (hent.node ω) (hent.node ω') (hent.same ω hg ω' h0) (hst ω) hω

/-- Atoms form a partition. -/
theorem ownAtom_const :
    ownAtom F A_pass signOf s D u v st p E0 E j ω' = ownAtom F A_pass signOf s D u v st p E0 E j ω := by
  unfold ownAtom
  rw [ownHist_const u v hD hent hst hg hω]
  ext η
  rw [mem_histCyl, mem_histCyl]
  exact forall₂_congr fun c hc => by rw [mem_histCyl.1 hω c hc]

end Const

/-- **The conditional tile law on the run.**  On the history cylinder of `ω` at position `j`, the
probability that the first trial fails, in the run of the sample itself, is at most `b` times the
probability of the cylinder.  `b` bounds the failure under the fed law at the prestate of `ω`. -/
theorem posFail_cyl_le (hD : SweepLocOK D) (hent : EntryConst Good st p E0 E)
    (hst : ∀ ω, StoredEq (sched F A_pass signOf s) (SweepAccM.init _ (st ω)) ((p ω).2 E))
    (j : ℕ) (hj : j < (sched F A_pass signOf s).order.length)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (hg : Good ω) (hE : EntryReadsOK F s (E0 ω) (st ω))
    (hal : ∀ i (hi : i < (sched F A_pass signOf s).order.length), i < j →
      (sweepDec D u v ω (p ω) E (sched F A_pass signOf s).order[i]).accept = true →
      (mainEndM (sched F A_pass signOf s) ω (ownAcc F A_pass signOf s D u v st p E i ω)
        (sched F A_pass signOf s).order[i]).spatialAlarm = false) {b : ℝ}
    (hb : (@tileP (histFeed ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
          (ownAcc F A_pass signOf s D u v st p E j ω).st
          (histR0 F A_pass signOf s (ownHist F A_pass signOf s D u v st p E0 E j ω)
            (sched F A_pass signOf s).order[j])
          (ownAcc F A_pass signOf s D u v st p E j ω).mass) P H _ _
          ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])).eventProb
        (trialFailM ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j])
          (ownAcc F A_pass signOf s D u v st p E j ω).st
          (ownAcc F A_pass signOf s D u v st p E j ω).mass
          (signOf (ownAcc F A_pass signOf s D u v st p E j ω).st) A_pass) ≤ b) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (ownAtom F A_pass signOf s D u v st p E0 E j ω ∩
          posFail F A_pass signOf s D u v st p E j (sched F A_pass signOf s).order[j]) ≤
      b * (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (ownAtom F A_pass signOf s D u v st p E0 E j ω) := by
  have hist := histOK_sched F A_pass signOf s ω (sweepDec D u v ω (p ω) E) (st ω) (E0 ω) j hj
    (hE.at_prefix ω _ (st ω) hj.le) fun i hi hij x r hr => sweep_reads_prefix (sched F A_pass signOf s) ω _
      (st ω) (fun k => I.K0_sub_test s k false) hj.le hal i hi hij x r hr
  have h := trialFailM_piece_prob_le (tileEmb F A_pass signOf s (sched F A_pass signOf s).order[j]) _ _ _
    (hist_fix F A_pass signOf s ω (ownHist F A_pass signOf s D u v st p E0 E j ω) _)
    (hist_fresh F A_pass signOf s ω (ownHist F A_pass signOf s D u v st p E0 E j ω) _) _ hist
    (ownAcc F A_pass signOf s D u v st p E j ω).mass
    (signOf (ownAcc F A_pass signOf s D u v st p E j ω).st) A_pass hb
  refine le_trans (Replay.FiniteProductSpace.eventProb_mono _ fun ω' hω' => ?_) h
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hω'
  refine Finset.mem_filter.2 ⟨h1, ?_⟩
  have h3 := (Finset.mem_filter.1 h2).2
  rw [ownAcc_const u v hD hent hst hg h1 hj.le] at h3
  exact h3

/-- **The same on a union `G` of history cylinders** (a condition on the prestate of the tile). -/
theorem posFail_le (hD : SweepLocOK D) (hent : EntryConst Good st p E0 E)
    (hst : ∀ ω, StoredEq (sched F A_pass signOf s) (SweepAccM.init _ (st ω)) ((p ω).2 E))
    (j : ℕ) (k : Fin (sched F A_pass signOf s).nT) (G : Finset (FullOmega H.L H.m PrivCoord PrivVal))
    (hgood : ∀ ω ∈ G, Good ω) (hG : ∀ ω ∈ G, ownAtom F A_pass signOf s D u v st p E0 E j ω ⊆ G) {b : ℝ}
    (hb : ∀ ω ∈ G, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (ownAtom F A_pass signOf s D u v st p E0 E j ω ∩ posFail F A_pass signOf s D u v st p E j k) ≤
      b * (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (ownAtom F A_pass signOf s D u v st p E0 E j ω)) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (G ∩ posFail F A_pass signOf s D u v st p E j k) ≤
      b * (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb G :=
  eventProb_le_of_atoms _ (ownAtom F A_pass signOf s D u v st p E0 E j)
    (fun ω => self_mem_histCyl ω _) G _
    (fun ω hω _ h => ownAtom_const u v hD hent hst (hgood ω hω) h) hG hb

/-! ## 4. Seeds of samples which differ in later flips -/

omit [Fintype PrivCoord] [DecidableEq PrivCoord] in
/-- The flip `(x, i)` as an unread flip of stage `n`: `i + 1 = n + r`. -/
lemma physCoord_flip {n : ℕ} {x y : Torus3D H.L} {i : Fin (H.m - 1)} {r : Fin (H.m - n)}
    (h : (Sum.inr (Sum.inl (x, i)) : FullCoord H.L H.m PrivCoord) = physCoord H PrivCoord n y r) :
    x = y ∧ i.val + 1 = n + r.val := by
  cases n with
  | zero =>
    rcases r with ⟨_ | r, hr⟩
    · simp [physCoord] at h
    · simp only [physCoord, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      have := congrArg Fin.val h.2
      simp only at this ⊢
      exact ⟨h.1, by omega⟩
  | succ n =>
    simp only [physCoord, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
    have := congrArg Fin.val h.2
    simp only at this ⊢
    exact ⟨h.1, by omega⟩

variable (F A_pass signOf s) in
/-- **`SeedDiff`**: two samples equal off the flips `(x, i)`, `x ∈ S`, `j ≤ i + 1`, with `s + 1 ≤ j`,
have tile seeds of stage `s` which differ only in later flips of sites of `S`. -/
theorem sched_seedDiff (S : Finset (Torus3D H.L)) {j : ℕ} (hj : s.val + 1 ≤ j)
    {ω ω' : FullOmega H.L H.m PrivCoord PrivVal}
    (h : ∀ c, c ∉ Anderson3D.HeatExec.futureFlipCoords (PrivCoord := PrivCoord) S j → ω c = ω' c) :
    SeedDiff (sched F A_pass signOf s) S ω ω' := by
  intro k c hne
  have hc : (tileEmb F A_pass signOf s k).emb c ∈ Anderson3D.HeatExec.futureFlipCoords (PrivCoord := PrivCoord) S j := by
    by_contra hn
    exact hne (seed_agree F A_pass signOf s k c (h _ hn).symm)
  unfold Anderson3D.HeatExec.futureFlipCoords at hc
  obtain ⟨⟨x, i⟩, hxi, he⟩ := Finset.mem_image.1 hc
  obtain ⟨hx, hi⟩ := Finset.mem_product.1 hxi
  have hi := (Finset.mem_filter.1 hi).2
  dsimp only at hx hi he
  cases c with
  | slot q =>
    have h1 := he.trans (fullEmb_slot (F.S s k) q)
    simp at h1
  | phys z r =>
    have h1 := he.trans (fullEmb_phys (F.S s k) z r)
    obtain ⟨h2, h3⟩ := physCoord_flip h1
    exact ⟨z, r, rfl, h2 ▸ hx, fun h0 => by omega⟩

/-! ## 5. Coordinates of true signs -/

/-- All coordinates of the true signs of the sites of `S`: first sign and all flips. -/
def trueSignReads (S : Finset (Torus3D H.L)) : Finset (FullCoord H.L H.m PrivCoord) :=
  S.image Sum.inl ∪ (S ×ˢ (Finset.univ : Finset (Fin (H.m - 1)))).image fun q => Sum.inr (Sum.inl q)

omit [Fintype PrivCoord] [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)] in
/-- They determine the true signs. -/
lemma trueSign_of_reads {S : Finset (Torus3D H.L)} {ω ω' : FullOmega H.L H.m PrivCoord PrivVal}
    (h : ∀ c ∈ trueSignReads (PrivCoord := PrivCoord) S, ω' c = ω c) {x : Torus3D H.L} (hx : x ∈ S) :
    fullOmegaTrueSign ω' x = fullOmegaTrueSign ω x := by
  unfold fullOmegaTrueSign
  have h1 : ω' (.inl x) = ω (.inl x) := h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  have h2 : (fun i => ω' (.inr (.inl (x, i)))) = fun i => ω (.inr (.inl (x, i))) := funext fun i =>
    h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_product.2 ⟨hx, Finset.mem_univ i⟩)))
  rw [h1]
  exact congrArg (fun f => reverseSignAt _ f 1) h2

omit [Fintype PrivCoord] in
/-- They contain no private coordinate, and unread flips only of sites of `S`. -/
lemma mem_trueSignReads {S : Finset (Torus3D H.L)} :
    (∀ c : PrivCoord, (Sum.inr (Sum.inr c) : FullCoord H.L H.m PrivCoord) ∉ trueSignReads S) ∧
    ∀ n x (r : Fin (H.m - n)), physCoord H PrivCoord n x r ∈ trueSignReads S → x ∈ S := by
  refine ⟨fun c hc => ?_, fun n x r hx => ?_⟩
  · simp [trueSignReads] at hc
  · cases n with
    | zero =>
      rcases r with ⟨_ | r, hr⟩ <;> simp [physCoord, trueSignReads] at hx <;> exact hx
    | succ n => simp [physCoord, trueSignReads] at hx; exact hx

end Own

end

end Anderson3D.GapA.Sched
