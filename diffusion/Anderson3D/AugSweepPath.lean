import Anderson3D.AugSweepFreed
import Anderson3D.AugSweepBlock
import Anderson3D.AugSweepCrude
import Anderson3D.GapLocStep

/-!
# The augmented sweep, part 14: one elimination for a sequence of slots

The kernels and live sets of a sweep, for the run.

* `Node`, `Slot`, `Path`: a kernel with its live set; one slot between two nodes, which is one step of `SweepData`; a
  sequence of slots with the sum of its records. A path is extended by one slot at a time (`Path.snoc`), so the slots of
  all tiles of a sweep can be joined.
* `StepRow`: what one slot of a trial does to the slots, the masses and the active set. `stepRow_free` proves it for the
  free run of the construction in every regime.
* `slot_of_step`: a slot of a trial is a `Slot` between the stacked kernels of the two states, with the record `recSt`.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Anderson3D.StageState Anderson3D.OrdinaryTile
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A kernel with its set of live indices. -/
structure Node (ι : Type*) where
  M : Matrix ι ι ℂ
  S : Finset ι

/-- One slot from `a` to `b` with the pivot `p`, its weight `θ` and the record `J`. -/
structure Slot (a b : Node ι) (p : Option ι) (θ : ℂ) (J : Matrix ι ι ℂ) : Prop where
  anti : b.S ⊆ a.S
  piv_mem : ∀ x, p = some x → x ∈ a.S ∧ x ∉ b.S
  den : ∀ x, p = some x → 1 - θ * a.M x x ≠ 0
  J_supp : ∀ i l, i ∉ b.S ∨ l ∉ b.S → J i l = 0
  step_piv : ∀ x, p = some x → ∀ i ∈ b.S, ∀ l ∈ b.S,
    b.M i l = a.M i l + a.M i x * (θ / (1 - θ * a.M x x)) * a.M x l + J i l
  step_none : p = none → ∀ i ∈ b.S, ∀ l ∈ b.S, b.M i l = a.M i l + J i l

/-- A sequence of slots from `a` to `b` whose records have the sum `J`. Every slot has the property `Q`, a property of
the node before it, the pivot, the weight and the live set after it. -/
def Path (Q : Node ι → Option ι → ℂ → Finset ι → Prop) (a b : Node ι) (J : Matrix ι ι ℂ) : Prop :=
  ∃ (n : ℕ) (D : SweepData ι n), D.M 0 = a.M ∧ D.S 0 = a.S ∧ D.M n = b.M ∧ D.S n = b.S ∧ D.Jtot = J ∧
    ∀ k < n, Q ⟨D.M k, D.S k⟩ (D.piv k) (D.θ k) (D.S (k + 1))

variable {Q : Node ι → Option ι → ℂ → Finset ι → Prop}

lemma Path.refl (a : Node ι) : Path Q a a 0 := by
  refine ⟨0, ⟨fun _ => a.M, fun _ => a.S, fun _ => none, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl,
    rfl, by simp [SweepData.Jtot], fun k hk => absurd hk (Nat.not_lt_zero k)⟩ <;>
  exact fun k hk => absurd hk (Nat.not_lt_zero k)

/-- The sequence `f 0, ..., f n, z`. -/
def snocA {α : Type*} (f : ℕ → α) (z : α) (n k : ℕ) : α := if k ≤ n then f k else z

/-- The sequence `f 0, ..., f (n-1), z`. -/
def snocB {α : Type*} (f : ℕ → α) (z : α) (n k : ℕ) : α := if k < n then f k else z

lemma snocA_le {α : Type*} {f : ℕ → α} {z : α} {n k : ℕ} (h : k ≤ n) : snocA f z n k = f k := ite_eq_left h
lemma snocA_end {α : Type*} {f : ℕ → α} {z : α} {n : ℕ} : snocA f z n (n + 1) = z := ite_eq_right (by omega)
lemma snocB_lt {α : Type*} {f : ℕ → α} {z : α} {n k : ℕ} (h : k < n) : snocB f z n k = f k := ite_eq_left h
lemma snocB_end {α : Type*} {f : ℕ → α} {z : α} {n : ℕ} : snocB f z n n = z := ite_eq_right (lt_irrefl n)

/-- A sweep with one more slot. -/
def SweepData.snoc {n : ℕ} (D : SweepData ι n) {b c : Node ι} {J' : Matrix ι ι ℂ} {p : Option ι} {θ : ℂ}
    (h3 : D.M n = b.M) (h4 : D.S n = b.S) (h' : Slot b c p θ J') : SweepData ι (n + 1) where
  M := snocA D.M c.M n
  S := snocA D.S c.S n
  piv := snocB D.piv p n
  θ := snocB D.θ θ n
  J := snocB D.J J' n
  anti k hk := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [snocA_le hk.le, snocA_le (Nat.succ_le_of_lt hk)]; exact D.anti k hk
    · rw [snocA_le le_rfl, snocA_end, h4]; exact h'.anti
  piv_mem k hk x hx := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [snocB_lt hk] at hx
      rw [snocA_le hk.le, snocA_le (Nat.succ_le_of_lt hk)]; exact D.piv_mem k hk x hx
    · rw [snocB_end] at hx
      rw [snocA_le le_rfl, snocA_end, h4]; exact h'.piv_mem x hx
  den k hk x hx := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [snocB_lt hk] at hx
      rw [snocA_le hk.le, snocB_lt hk]; exact D.den k hk x hx
    · rw [snocB_end] at hx
      rw [snocA_le le_rfl, snocB_end, h3]; exact h'.den x hx
  J_supp k hk i l hil := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [snocA_le (Nat.succ_le_of_lt hk)] at hil
      rw [snocB_lt hk]; exact D.J_supp k hk i l hil
    · rw [snocA_end] at hil
      rw [snocB_end]; exact h'.J_supp i l hil
  step_piv k hk x hx i hi l hl := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [snocB_lt hk] at hx
      rw [snocA_le (Nat.succ_le_of_lt hk)] at hi hl
      rw [snocA_le hk.le, snocA_le (Nat.succ_le_of_lt hk), snocB_lt hk, snocB_lt hk]
      exact D.step_piv k hk x hx i hi l hl
    · rw [snocB_end] at hx
      rw [snocA_end] at hi hl
      rw [snocA_le le_rfl, snocA_end, snocB_end, snocB_end, h3]
      exact h'.step_piv x hx i hi l hl
  step_none k hk hx i hi l hl := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [snocB_lt hk] at hx
      rw [snocA_le (Nat.succ_le_of_lt hk)] at hi hl
      rw [snocA_le hk.le, snocA_le (Nat.succ_le_of_lt hk), snocB_lt hk]
      exact D.step_none k hk hx i hi l hl
    · rw [snocB_end] at hx
      rw [snocA_end] at hi hl
      rw [snocA_le le_rfl, snocA_end, snocB_end, h3]
      exact h'.step_none hx i hi l hl

/-- **One more slot.** -/
theorem Path.snoc {a b c : Node ι} {J J' : Matrix ι ι ℂ} {p : Option ι} {θ : ℂ} (h : Path Q a b J)
    (h' : Slot b c p θ J') (hQ : Q b p θ c.S) : Path Q a c (J + J') := by
  obtain ⟨n, D, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨n + 1, D.snoc h3 h4 h', (snocA_le (f := D.M) (z := c.M) (Nat.zero_le n)).trans h1,
    (snocA_le (f := D.S) (z := c.S) (Nat.zero_le n)).trans h2, snocA_end,
    snocA_end, ?_, fun k hk => ?_⟩
  · rw [← h5]
    unfold SweepData.Jtot
    rw [Finset.sum_range_succ]
    exact congrArg₂ _ (Finset.sum_congr rfl fun k hk => snocB_lt (Finset.mem_range.1 hk)) snocB_end
  · change Q ⟨snocA D.M c.M n k, snocA D.S c.S n k⟩ (snocB D.piv p n k) (snocB D.θ θ n k) (snocA D.S c.S n (k + 1))
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [snocA_le hk.le, snocA_le hk.le, snocB_lt hk, snocB_lt hk, snocA_le (Nat.succ_le_of_lt hk)]; exact h6 k hk
    · rw [snocA_le le_rfl, snocA_le le_rfl, snocB_end, snocB_end, snocA_end, h3, h4]; exact hQ

end Abstract

/-! ## One slot of a trial -/

section Trial

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- The effect of a slot with the site `x`. -/
structure StepRow (st st' : TileExecState P H T) (x : Torus3D H.L) : Prop where
  mem : x ∈ st.remSlots
  rem : st.remSlots.toFinset \ st'.remSlots.toFinset = {x}
  rem_sub : ∀ y ∈ st'.remSlots, y ∈ st.remSlots
  act : st'.curSt.activeSet ⊆ st.curSt.activeSet
  mass_ne : ∀ y ∈ st'.curSt.activeSet, y ≠ x → st'.portMass y = st.portMass y
  mass_x : x ∈ st'.curSt.activeSet → st'.portMass x = P.q
  /-- at a terminal site nothing happens -/
  skip : x ∉ st.curSt.activeSet → st'.curSt.activeSet = st.curSt.activeSet

lemma mem_act {L : ℕ} [NeZero L] {st : GlobalStageState L} {i : Torus3D L} :
    i ∈ st.activeSet ↔ (st.site i).kind ≠ .terminal := by simp [GlobalStageState.activeSet]

/-- **Every slot of a free run without alarm**, in every regime. -/
theorem stepRow_free (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (m : Torus3D H.L → ℝ)
    (σ : Torus3D H.L → Bool) (A : ℝ) (ω : TileOmega P H T)
    (hal : (runTileFreeM T st0 m σ A T.numSlots ω).spatialAlarm = false) {n : ℕ} (hn : n < T.numSlots) :
    ∃ x, StepRow (runTileFreeM T st0 m σ A n ω) (runTileFreeM T st0 m σ A (n + 1) ω) x := by
  have hal' : ∀ j ≤ T.numSlots, (runTileFreeM T st0 m σ A j ω).spatialAlarm = false := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => exact hal
    | of_succ k _ ih => exact GapA.Exec.runTileFreeM_noAlarm_prev T st0 m σ A ω k ih
  obtain ⟨hI, hlen⟩ := GapA.Exec.runTileFreeM_inv T st0 m σ A ω n hn.le (hal' n hn.le)
  have hidx := GapA.Exec.runTileFreeM_stepIdx T st0 m σ A ω n
  have hstop := (GapA.Exec.runTileFreeM_stopped T st0 m σ A ω n).trans (hal' n hn.le)
  have hal1 := hal' (n + 1) hn
  change (clearStop (stepTileExec T A ω (runTileFreeM T st0 m σ A n ω))).spatialAlarm = false at hal1
  change ∃ x, StepRow _ (clearStop (stepTileExec T A ω (runTileFreeM T st0 m σ A n ω))) x
  have hnd : (runTileFreeM T st0 m σ A n ω).remSlots.Nodup := hI.rem_nd
  generalize runTileFreeM T st0 m σ A n ω = st at *
  have hk : st.stepIdx < T.numSlots := by rw [hidx]; exact hn
  have hrem : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < st.remSlots.length := by
    have h := (omegaLehmer T ω ⟨st.stepIdx, hk⟩).isLt
    have h' : (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val < T.numSlots - st.stepIdx := h
    omega
  obtain ⟨h1, h2⟩ := GapLoc.freeStep_cases T A ω st hk hstop hrem
  set j := (omegaLehmer T ω ⟨st.stepIdx, hk⟩).val
  refine ⟨st.remSlots[j]'hrem, ?_⟩
  set x := st.remSlots[j]'hrem with hx
  set st' := clearStop (stepTileExec T A ω st)
  have hr : st.remSlots.toFinset \ st'.remSlots.toFinset = {x} := by
    ext y
    rw [h1, Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨h3, h4⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h3
      by_contra h
      refine h4 (List.mem_eraseIdx_iff_getElem.2 ⟨i, hi, fun h5 => h ?_, rfl⟩)
      subst h5; rfl
    · rintro rfl
      refine ⟨List.getElem_mem _, fun h => ?_⟩
      obtain ⟨i, hi, h3, h4⟩ := List.mem_eraseIdx_iff_getElem.1 h
      exact h3 ((List.Nodup.getElem_inj_iff hnd).1 h4)
  have hrs : ∀ y ∈ st'.remSlots, y ∈ st.remSlots := fun y hy => by
    rw [h1] at hy; exact List.mem_of_mem_eraseIdx hy
  have hP := fun (hne : (st.curSt.site x).kind ≠ .terminal) (h : x ∉ st.curSt.activeSet) => h (mem_act.2 hne)
  cases h2 with
  | skip hkt hsite _ _ hmass _ =>
    refine ⟨List.getElem_mem _, hr, hrs, ?_, fun y _ _ => congrFun hmass y, fun h => ?_, fun _ => ?_⟩
    · intro y hy; rw [mem_act, hsite] at hy; exact mem_act.2 hy
    · rw [mem_act, hsite] at h; exact absurd hkt h
    · ext y; rw [mem_act, mem_act, hsite]
  | aux hkt _ hsite _ _ hmass _ =>
    refine ⟨List.getElem_mem _, hr, hrs, ?_, fun y _ h => by rw [hmass]; exact ite_eq_right h,
      fun _ => by rw [hmass]; exact ite_eq_left rfl, fun h => absurd h (hP hkt)⟩
    intro y hy
    by_cases h : y = x
    · rw [h]; exact mem_act.2 hkt
    · rw [mem_act, hsite] at hy
      dsimp only at hy
      rw [ite_eq_right h] at hy; exact mem_act.2 hy
  | flip hkt _ _ hsite _ _ hmass _ =>
    have hkt' : (st.curSt.site x).kind ≠ .terminal := by rw [hkt]; exact fun h => by cases h
    refine ⟨List.getElem_mem _, hr, hrs, ?_, fun y _ h => by rw [hmass]; exact ite_eq_right h,
      fun _ => by rw [hmass]; exact ite_eq_left rfl, fun h => absurd h (hP hkt')⟩
    intro y hy
    by_cases h : y = x
    · rw [h]; exact mem_act.2 hkt'
    · rw [mem_act, hsite] at hy
      dsimp only at hy
      rw [ite_eq_right h] at hy; exact mem_act.2 hy
  | cascade hkt _ _ _ hsite _ _ hmass _ =>
    have hkt' : (st.curSt.site x).kind ≠ .terminal := by rw [hkt]; exact fun h => by cases h
    have hq : ∀ y ∈ st'.curSt.activeSet, y ∉ (GapLoc.slotCascade T ω st x).queried := fun y hy h => by
      rw [mem_act, hsite] at hy
      dsimp only at hy
      rw [ite_eq_left h] at hy; exact hy rfl
    refine ⟨List.getElem_mem _, hr, hrs, fun y hy => ?_, fun y hy _ => ?_,
      fun h => absurd (GapLoc.root_mem_queried _ _ _ _ _ _) (hq _ h), fun h => absurd h (hP hkt')⟩
    · have := hq y hy
      rw [mem_act, hsite] at hy
      dsimp only at hy
      rw [ite_eq_right this] at hy; exact mem_act.2 hy
    · rw [hmass]; exact ite_eq_right (hq y hy)
  | abort _ _ _ _ _ _ hal _ _ => rw [hal] at hal1; exact Bool.noConfusion hal1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The node of a tile state: the stacked kernel and the live set. -/
def nodeT (κ : ℂ →+* ℂ) (U : Matrix ι (Torus3D H.L) ℂ) (bit : Torus3D H.L → ι) (st : TileExecState P H T) : Node ι :=
  ⟨boxM (liveT U bit st) (stackK κ U st), liveT U bit st⟩

lemma mem_liveT {U : Matrix ι (Torus3D H.L) ℂ} {bit : Torus3D H.L → ι} {st : TileExecState P H T} {i : ι} :
    i ∈ liveT U bit st ↔ (∀ z, U i z ≠ 0 → z ∈ st.curSt.activeSet) ∧ ∀ x, i = bit x → st.portMass x = 1 := by
  simp [liveT, liveS]

/-- The pivot of a slot: the bit of the site, if the site is active. -/
def pivO (bit : Torus3D H.L → ι) (st : TileExecState P H T) (x : Torus3D H.L) : Option ι :=
  if x ∈ st.curSt.activeSet then some (bit x) else none

/-- **A slot of a trial is a slot of the elimination.** `hrow`: the bit row of `x` is the unit vector. -/
theorem slot_of_step {κ : ℂ →+* ℂ} {U : Matrix ι (Torus3D H.L) ℂ} {bit : Torus3D H.L → ι}
    (hrow : ∀ x z, U (bit x) z = if z = x then 1 else 0) {st st' : TileExecState P H T} {x : Torus3D H.L}
    (h : StepRow st st' x) (hq : P.q ≠ 1) (hsym : st.fullGᵀ = st.fullG)
    (hmass : x ∈ st.curSt.activeSet → st.portMass x = 1)
    (hden : x ∈ st.curSt.activeSet → 1 - pivA T κ st x * (rawH T st x x * κ (rawH T st x x)) ≠ 0) :
    Slot (nodeT κ U bit st) (nodeT κ U bit st') (pivO bit st x) (pivA T κ st x)
      (boxM (liveT U bit st) (recSt κ U bit st st')) := by
  have hbx : ∀ y, U (bit y) y ≠ 0 := fun y => by rw [hrow]; simp
  have hbinj : Function.Injective bit := fun y y' e => by
    by_contra hne
    have h1 := hrow y y
    rw [e, hrow] at h1
    simp [hne] at h1
  have hused : usedX st st' = if x ∈ st.curSt.activeSet then {x} else ∅ := by
    unfold usedX
    rw [h.rem]
    split_ifs with hx
    · exact Finset.singleton_inter_of_mem hx
    · exact Finset.singleton_inter_of_notMem hx
  have hanti : liveT U bit st' ⊆ liveT U bit st := fun i hi => by
    obtain ⟨h1, h2⟩ := mem_liveT.1 hi
    refine mem_liveT.2 ⟨fun z hz => h.act (h1 z hz), fun y hy => ?_⟩
    have hya := h1 y (hy ▸ hbx y)
    by_cases hyx : y = x
    · rw [hyx]; exact hmass (h.act (hyx ▸ hya))
    · rw [← h.mass_ne y hya hyx]; exact h2 y hy
  -- the indices which are lost
  have hlost : ∀ i ∈ liveT U bit st, i ∉ liveT U bit st' → i ∈ lostIx U bit st st' := fun i hi hi' => by
    obtain ⟨h1, h2⟩ := mem_liveT.1 hi
    unfold lostIx
    rw [Finset.mem_union]
    by_cases ht : ∀ z, U i z ≠ 0 → z ∈ st'.curSt.activeSet
    · left
      rw [mem_liveT, not_and] at hi'
      have h3 := hi' ht
      push Not at h3
      obtain ⟨y, rfl, hy⟩ := h3
      have hya := ht y (hbx y)
      have hyx : y = x := by
        by_contra hne
        exact hy ((h.mass_ne y hya hne).trans (h2 y rfl))
      subst hyx
      rw [hused, ite_eq_left (h.act hya)]
      exact Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)
    · right
      push Not at ht
      obtain ⟨z, hz, hz'⟩ := ht
      exact mem_touch.2 ⟨z, Finset.mem_sdiff.2 ⟨h1 z hz, hz'⟩, hz⟩
  have hkeep : ∀ i ∈ liveT U bit st', i ∉ lostIx U bit st st' := fun i hi => by
    obtain ⟨h1, h2⟩ := mem_liveT.1 hi
    unfold lostIx
    rw [Finset.mem_union, not_or]
    constructor
    · intro hc
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
      rw [hused] at hy
      split_ifs at hy with hx
      · rw [Finset.mem_singleton] at hy
        subst hy
        have h3 := h1 y (hbx y)
        exact hq ((h.mass_x h3).symm.trans (h2 y rfl))
      · exact absurd hy (Finset.notMem_empty _)
    · intro hc
      obtain ⟨z, hz, hzU⟩ := mem_touch.1 hc
      exact (Finset.mem_sdiff.1 hz).2 (h1 z hzU)
  -- the entries of the stacked kernel at the pivot
  have hsy : ∀ y z, rawH T st y z = rawH T st z y := fun y z => by
    have := congrFun (congrFun hsym z) y
    unfold rawH
    simp only [and_comm (a := y ∈ st.curSt.activeSet)]
    rw [show st.fullG y z = st.fullG z y from this]
  have hPi : ∀ i, stackK κ U st i (bit x) = stackP κ U st i x := fun i => by
    unfold stackK stackP
    have : (U * rawH T st * Uᵀ) i (bit x) = (U * rawH T st) i x := by
      rw [Matrix.mul_apply]; simp [Matrix.transpose_apply, hrow]
    rw [this]
  have hPl : ∀ i, stackK κ U st (bit x) i = stackP κ U st i x := fun i => by
    rw [← hPi]
    have : (U * rawH T st * Uᵀ) (bit x) i = (U * rawH T st * Uᵀ) i (bit x) := by
      have e : (U * rawH T st * Uᵀ)ᵀ = U * rawH T st * Uᵀ := by
        have e' : (rawH T st)ᵀ = rawH T st := by ext y z; exact hsy z y
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, e', Matrix.mul_assoc]
      exact congrFun (congrFun e i) (bit x)
    unfold stackK; rw [this]
  have hPx : stackK κ U st (bit x) (bit x) = rawH T st x x * κ (rawH T st x x) := by
    rw [hPi]; unfold stackP
    have : (U * rawH T st) (bit x) x = rawH T st x x := by rw [Matrix.mul_apply]; simp [hrow]
    rw [this]
  have hbS : x ∈ st.curSt.activeSet → bit x ∈ liveT U bit st := fun hx => mem_liveT.2
    ⟨fun z hz => by rw [hrow] at hz; have : z = x := by simpa using hz
                    rw [this]; exact hx, fun y hy => by rw [← hbinj hy]; exact hmass hx⟩
  have hbS' : bit x ∉ liveT U bit st' := fun hc => by
    obtain ⟨h1, h2⟩ := mem_liveT.1 hc
    exact hq ((h.mass_x (h1 x (hbx x))).symm.trans (h2 x rfl))
  have hin : ∀ {B : Finset ι} {M : Matrix ι ι ℂ} {i j : ι}, i ∈ B → j ∈ B → boxM B M i j = M i j :=
    fun h1 h2 => ite_eq_left ⟨h1, h2⟩
  have hrecS : ∀ i ∈ liveT U bit st', ∀ j ∈ liveT U bit st', recSt κ U bit st st' i j = stackK κ U st' i j -
      stackK κ U st i j - ∑ y ∈ usedX st st', stackP κ U st i y * pivC T κ st y * stackP κ U st j y := fun i hi j hj => by
    unfold recSt cut
    exact ite_eq_right (not_or.2 ⟨hkeep i hi, hkeep j hj⟩)
  refine ⟨hanti, fun y hy => ?_, fun y hy => ?_, fun i j hij => ?_, fun y hy i hi j hj => ?_, fun hy i hi j hj => ?_⟩
  · unfold pivO at hy
    split_ifs at hy with hx
    · cases hy; exact ⟨hbS hx, hbS'⟩
  · unfold pivO at hy
    split_ifs at hy with hx
    · cases hy
      change 1 - _ * boxM (liveT U bit st) (stackK κ U st) (bit x) (bit x) ≠ 0
      rw [hin (hbS hx) (hbS hx), hPx]; exact hden hx
  · unfold boxM
    split_ifs with h1
    · unfold recSt cut
      refine ite_eq_left ?_
      rcases hij with h2 | h2
      · exact Or.inl (hlost i h1.1 h2)
      · exact Or.inr (hlost j h1.2 h2)
    · rfl
  · unfold pivO at hy
    split_ifs at hy with hx
    · cases hy
      have hi : i ∈ liveT U bit st' := hi
      have hj : j ∈ liveT U bit st' := hj
      change boxM (liveT U bit st') (stackK κ U st') i j = boxM (liveT U bit st) (stackK κ U st) i j +
        boxM (liveT U bit st) (stackK κ U st) i (bit x) * (_ / (1 - _ * boxM (liveT U bit st) (stackK κ U st) (bit x)
          (bit x))) * boxM (liveT U bit st) (stackK κ U st) (bit x) j + boxM (liveT U bit st) (recSt κ U bit st st') i j
      rw [hin hi hj, hin (hanti hi) (hanti hj), hin (hanti hi) (hbS hx), hin (hbS hx) (hbS hx), hin (hbS hx) (hanti hj),
        hin (hanti hi) (hanti hj), hrecS i hi j hj, hused, ite_eq_left hx, Finset.sum_singleton, hPx, hPi, hPl]
      unfold pivC
      ring
  · unfold pivO at hy
    split_ifs at hy with hx
    have hi : i ∈ liveT U bit st' := hi
    have hj : j ∈ liveT U bit st' := hj
    change boxM (liveT U bit st') (stackK κ U st') i j = boxM (liveT U bit st) (stackK κ U st) i j +
      boxM (liveT U bit st) (recSt κ U bit st st') i j
    rw [hin hi hj, hin (hanti hi) (hanti hj), hin (hanti hi) (hanti hj), hrecS i hi j hj, hused, ite_eq_right hx,
      Finset.sum_empty]
    ring

end Trial

end

end Anderson3D.AugSweep
