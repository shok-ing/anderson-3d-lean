import Anderson3D.PrefixLimStep

/-!
# The run and the followed branch near the limit

* `tc_dead`, `tc_init`, `tc_run` : **the state of a prescribed branch after `k` queries is tame**, for every `k`.
* `SameTab` : two contexts with the same tables follow the same addresses and have the same energy cuts (`SameTab.cuts`).
* `heatCuts_fix` : **the set of the energy cuts of a heat context is eventually constant.**
* `tc_final` : the final state of the branch followed at a fixed energy is tame.
-/

namespace Anderson3D.PrefixLim

open Filter Topology Set Matrix
open scoped ComplexOrder
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.PrefixTree Anderson3D.HeatExec Anderson3D.AdaptiveHeat
open Anderson3D.HeatScores Anderson3D.HeatDynamics Anderson3D.GapBIn Anderson3D.PrefixRule
open AndersonTools AndersonTools.Traces AndersonTools.Freedman

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]
  {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} {L : ℝ → X → ℕ} [∀ κ x, NeZero (L κ x)]
  {ctx : ∀ κ x, HeatExecCtx (L κ x)} {e : ∀ κ x, n ≃ {z // z ∈ (ctx κ x).D.inp.Q}} {a₀ b₀ : ℝ}

/-! ## The start -/

section Start

variable [∀ κ, NeBot (l κ)]

omit [DecidableEq n] in
/-- The dead state is tame. -/
theorem tc_dead (hc : TCtx l C ctx e a₀ b₀) : TC l C fun κ x => pullSt (e κ x) (deadRichState (ctx κ x)) where
  status := stableOn_const _
  read := stable_of_eq ∅ fun _ _ => Eventually.of_forall fun _ => Finset.map_empty _
  piv := stableOn_const _
  queue := stableOn_const _
  level := stableOn_const _
  extra := stableOn_const _
  revC := stable_of_eq ∅ fun _ _ => Eventually.of_forall fun _ => Finset.map_empty _
  eC := stableOn_const _
  eR := stableOn_const _
  cell := .of_eq (a₀, b₀, 1, (a₀ + b₀) / 2) fun κ hκ => by
    filter_upwards [hc.lo κ hκ, hc.hi κ hκ] with x h1 h2
    change ((ctx κ x).D.E_lo, (ctx κ x).D.E_hi, (1 : ℝ), ((ctx κ x).D.E_lo + (ctx κ x).D.E_hi) / 2) = _
    rw [h1, h2]
  exit := .of_eq none fun _ _ => Eventually.of_forall fun _ => rfl
  y := .pi hc.y0
  G := .const 0
  tau := .const 1
  beta := hc.pow (-10)
  pd := .const 0
  hist := (TameOn.const (0 : Matrix n n ℂ)).congr fun κ _ => Eventually.of_forall fun x => by
    ext i j
    change (0 : ℂ) = if h : (e κ x j).1 ∈ (ctx κ x).D.extCoords then (0 : ℂ) else 0
    split_ifs <;> rfl
  rpos := .of_forall fun _ _ => ⟨1, one_pos, Eventually.of_forall fun _ => le_rfl⟩
  tpos := .of_forall fun _ _ => ⟨1, one_pos, Eventually.of_forall fun _ => le_rfl⟩
  bnn := .of_forall fun _ _ => Eventually.of_forall fun _ => Real.rpow_nonneg (ctx _ _).D.inp.ht_pos.le _

/-- State at the start of a cell. -/
def init0 {L : ℕ} [NeZero L] (ctx : HeatExecCtx L) (c : ℝ × ℝ × ℝ) : RichHeatState ctx :=
  { status := .active
    readSet := ∅
    yCur := ctx.D.inp.y0
    initLo := c.1
    initHi := c.2.1
    rho0 := c.2.2
    E_cur := (c.1 + c.2.1) / 2
    cellLo := c.1
    cellHi := c.2.1
    tau := 1
    beta := ctx.D.inp.t ^ (-10 : ℝ)
    level := 0
    G_full := (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 ((c.1 + c.2.1) / 2))⁻¹
    isExtra := false
    nextPivot := none
    queue := []
    blockOrigin := SiteOrd.firstSite ctx.D.inp.B
    blockRevs := ∅
    revCenters := ∅
    extraCount := 0
    extraRevCount := 0
    primCount := 0
    primDefectSq := 0
    histH := fun _ _ => 0
    cumScoreInc := fun _ => 0
    baseScoreInc := fun _ => 0
    phiVal := ctx.safeScorePhi ∅ ctx.D.inp.y0 (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 ((c.1 + c.2.1) / 2))⁻¹
      (ctx.D.inp.t ^ (-10 : ℝ)) c.2.2
    exitExcl := none }

lemma init_some {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} {a : Addr ctx} {c : ℝ × ℝ × ℝ} (h : ctx.initCells a.1 = some c)
    (h' : ctx.D.E_lo < c.2.1 ∧ c.1 < ctx.D.E_hi) : richInit ctx a = advanceLevels ctx a ctx.J_max (init0 ctx c) := by
  unfold richInit
  rw [h]
  exact ite_eq_left h'

lemma init_dead {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} {a : Addr ctx} (h : ∀ c, ctx.initCells a.1 = some c →
    ¬ (ctx.D.E_lo < c.2.1 ∧ c.1 < ctx.D.E_hi)) : richInit ctx a = deadRichState ctx := by
  unfold richInit
  cases hc : ctx.initCells a.1 with
  | none => rfl
  | some c => exact ite_eq_right (h c hc)

/-- The state at the start has the right inverse. -/
lemma init0_wk {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} {i : Fin ctx.M_init} {c : ℝ × ℝ × ℝ} (h : ctx.initCells i = some c) :
    Wk (init0 ctx c) := by
  have h1 := ctx.initCells_spec.1 i c h
  have hT : (init0 ctx c).T_ext = ∅ := Finset.image_empty _
  have hE : (c.1 + c.2.1) / 2 ∈ Icc ctx.D.E_lo ctx.D.E_hi := ⟨by linarith [h1.1, h1.2.1], by linarith [h1.2.1, h1.2.2.1]⟩
  refine ⟨?_, ?_, fun _ _ => rfl, ?_, ?_⟩
  · rw [hT, Finset.card_empty, Nat.cast_zero]; exact Real.rpow_nonneg ctx.D.inp.ht_pos.le _
  · rw [hT]; exact fun x hx => absurd hx (Finset.notMem_empty x)
  · rw [hT]; exact fun x hx => absurd hx (Finset.notMem_empty x)
  · exact (cutBox_apriori_exp_bound ctx.D ctx.ht_ok.1 ∅ (Finset.empty_subset _)
      (by rw [Finset.card_empty, Nat.cast_zero]; exact Real.rpow_nonneg ctx.D.inp.ht_pos.le _)
      (fun _ hx => absurd hx (Finset.notMem_empty _)) false ctx.D.inp.y0 ctx.D.hy0_bd
      (fun x hxQ hxnot => ctx.D.hreal_T0 x hxQ (by simpa using hxnot))
      (fun x hx => (ctx.D.hdamp_A0 x (by simpa using hx)).1) hE).1

/-- **The start of a branch is tame.** -/
theorem tc_init (hc : TCtx l C ctx e a₀ b₀) {a : ∀ κ x, Addr (ctx κ x)} (hi : StableOn l C fun κ x => (a κ x).1.val)
    (ha : ∀ j, StableOn l C fun κ x => slot (a κ x) j) : TC l C fun κ x => pullSt (e κ x) (richInit (ctx κ x) (a κ x)) := by
  refine (loc_TC _).cases hi fun i C1 h1 hi => (loc_TC _).casesF ((fix_init hc).mono h1) fun T C2 h2 hT => ?_
  have s := h2.trans h1
  have hcell : ∀ κ ∈ C2, ∀ᶠ x in l κ, (ctx κ x).initCells (a κ x).1 = T i := fun κ hκ => by
    filter_upwards [hi κ (h2 hκ), hT κ hκ, hc.lo κ (s hκ), hc.hi κ (s hκ)] with x q1 q2 q3 q4
    rw [← q2, ← q1, ← q3, ← q4]; rfl
  by_cases hg : ∃ c, T i = some c ∧ a₀ < c.2.1 ∧ c.1 < b₀
  swap
  · refine ((tc_dead hc).mono s).congr fun κ hκ => ?_
    filter_upwards [hcell κ hκ, hc.lo κ (s hκ), hc.hi κ (s hκ)] with x q1 q2 q3
    rw [init_dead fun c q => by rw [q2, q3]; exact fun q' => hg ⟨c, q1.symm.trans q, q'⟩]
  obtain ⟨c, hc1, hc2⟩ := hg
  have hcs := hc.mono s
  have hw : ∀ κ ∈ C2, ∀ᶠ x in l κ, Wk (init0 (ctx κ x) c) := fun κ hκ => (hcell κ hκ).mono fun x q => init0_wk (q.trans hc1)
  have h0 : TC l C2 fun κ x => pullSt (e κ x) (init0 (ctx κ x) c) :=
    { (tc_dead hc).mono s with
      status := stableOn_const _
      cell := .of_eq (c.1, c.2.1, c.2.2, (c.1 + c.2.1) / 2) fun _ _ => Eventually.of_forall fun _ => rfl
      G := tame_G (r := fun κ x => init0 (ctx κ x) c) hcs (.pi hcs.y0) (.const ((c.1 + c.2.1) / 2)) (.of_forall hw)
      rpos := .of_forall fun κ hκ => ⟨c.2.2, by
        obtain ⟨x, hx⟩ := (hcell κ hκ).exists
        exact ((ctx κ x).initCells_spec.1 _ c (hx.trans hc1)).2.2.2.1, Eventually.of_forall fun _ => le_rfl⟩ }
  refine (loc_TC _).cases hcs.J fun J C3 h3 hJ => ?_
  refine (tc_advance J (hcs.mono h3) (fun j => ((ha j).mono s).mono h3) (h0.mono h3) (.of_forall fun κ hκ => hw κ (h3 hκ))).congr
    fun κ hκ => ?_
  filter_upwards [hJ κ hκ, hcell κ (h3 hκ), hcs.lo κ (h3 hκ), hcs.hi κ (h3 hκ)] with x q1 q2 q3 q4
  rw [init_some (q2.trans hc1) (by rw [q3, q4]; exact hc2), q1]

/-! ## The run -/

/-- Replies in the chart. -/
def repC {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} (e : n ≃ {z // z ∈ ctx.D.inp.Q}) (ω : Replies ctx) (i : n) : Bool :=
  open Classical in if h : (e i).1 ∈ ctx.D.extCoords then ω ⟨(e i).1, h⟩ else false

omit [Fintype n] [DecidableEq n] in
lemma repC_pe {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} (e : n ≃ {z // z ∈ ctx.D.inp.Q}) (ω : Replies ctx) (c : {x // x ∈ ctx.D.extCoords}) :
    repC e ω (pe e c) = ω c := by
  have h := e_pe_val e c
  unfold repC
  rw [dite_eq_left (by rw [h]; exact c.2)]
  exact congrArg ω (Subtype.ext h)

/-- **The state of a prescribed branch after `k` queries is tame.** -/
theorem tc_run (hc : TCtx l C ctx e a₀ b₀) {a : ∀ κ x, Addr (ctx κ x)} (hi : StableOn l C fun κ x => (a κ x).1.val)
    (ha : ∀ j, StableOn l C fun κ x => slot (a κ x) j) {ω : ∀ κ x, Replies (ctx κ x)} (hω : StableOn l C fun κ x => repC (e κ x) (ω κ x))
    (k : ℕ) : TC l C fun κ x => pullSt (e κ x) (richRun (ctx κ x) (a κ x) k (ω κ x)) := by
  induction k with
  | zero => exact tc_init hc hi ha
  | succ k ih =>
    refine (loc_TC _).cases (ih.status.prodMk ih.piv) fun v C1 h1 hv => ?_
    obtain ⟨st, o⟩ := v
    by_cases hg : st = .active ∧ ∃ i, o = some i
    swap
    · refine (ih.mono h1).congr fun κ hκ => (hv κ hκ).mono fun x q => ?_
      simp only [Prod.mk.injEq] at q
      rcases run_succ (a κ x) k (ω κ x) with ⟨h2, c, h3, _⟩ | ⟨_, h2⟩
      · refine absurd ⟨q.1.symm.trans h2, pe (e κ x) c, q.2.symm.trans ?_⟩ hg
        change (richRun (ctx κ x) (a κ x) k (ω κ x)).nextPivot.map _ = _
        rw [h3]; rfl
      · rw [h2]
    obtain ⟨rfl, i, rfl⟩ := hg
    refine (loc_TC _).cases (hω.mono h1) fun w C2 h2 hw => ?_
    have s := h2.trans h1
    refine tc_step (hc.mono s) (a := a) (fun j => (ha j).mono s) (ih.mono s) (i := i) (s := w i) fun κ hκ => ?_
    filter_upwards [hv κ (h2 hκ), hw κ hκ] with x q q'
    simp only [Prod.mk.injEq] at q
    obtain ⟨c, q1, q2⟩ := Option.map_eq_some_iff.1 q.2
    rcases run_succ (a κ x) k (ω κ x) with ⟨h3, c', h4, h5⟩ | ⟨h3 | h3, _⟩
    · obtain rfl : c' = c := Option.some.inj (h4.symm.trans q1)
      refine ⟨c', q2, h4, h3, ((richRun_basic (ctx κ x) (a κ x) k (ω κ x)).1 c' h4).2, richRun_invariant (ctx κ x) (a κ x) k (ω κ x), ?_⟩
      rw [h5, ← q', ← q2, repC_pe]
    · exact absurd q.1 h3
    · rw [h3] at q1; cases q1

end Start

/-! ## Two contexts with the same tables -/

section Two

variable {L L' : ℕ} [NeZero L] [NeZero L'] {ctx : HeatExecCtx L} {ctx' : HeatExecCtx L'}

/-- The same numbers in two addresses. -/
def AdE (a : Addr ctx) (a' : Addr ctx') : Prop := a.1.val = a'.1.val ∧ ∀ j, slot a j = slot a' j

/-- The same tables. -/
structure SameTab (ω : Replies ctx) (ω' : Replies ctx') : Prop where
  mi : ctx.M_init = ctx'.M_init
  mc : ctx.M_child = ctx'.M_child
  jm : ctx.J_max = ctx'.J_max
  lo : ctx.D.E_lo = ctx'.D.E_lo
  hi : ctx.D.E_hi = ctx'.D.E_hi
  init : ∀ i i', i.val = i'.val → ctx.initCells i = ctx'.initCells i'
  run : ∀ a a', AdE a a' → (richRun ctx a ctx.N ω).status = (richRun ctx' a' ctx'.N ω').status ∧
    (richRun ctx a ctx.N ω).level = (richRun ctx' a' ctx'.N ω').level ∧
    (richRun ctx a ctx.N ω).exitExcl.map tabN = (richRun ctx' a' ctx'.N ω').exitExcl.map tabN

lemma AdE.eq_iff {a b : Addr ctx} {a' b' : Addr ctx'} (hJ : ctx.J_max = ctx'.J_max) (h : AdE a a') (h' : AdE b b') : a = b ↔ a' = b' := by
  have key : ∀ {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} (a b : Addr ctx), a = b ↔ a.1.val = b.1.val ∧ ∀ j < ctx.J_max, slot a j = slot b j := by
    intro L _ ctx a b
    refine ⟨fun h => by rw [h]; exact ⟨rfl, fun _ _ => rfl⟩, fun h => Prod.ext (Fin.ext h.1) (funext fun j => Fin.ext ?_)⟩
    have := h.2 j.val j.2
    unfold slot at this
    rwa [dite_eq_left j.2, dite_eq_left j.2] at this
  rw [key, key, h.1, h'.1, hJ]
  simp only [h.2, h'.2]

lemma pick_two {M M' : ℕ} (hM : M = M') {t : Fin M → Option (ℝ × ℝ)} {t' : Fin M' → Option (ℝ × ℝ)}
    (h : ∀ i i', i.val = i'.val → t i = t' i') (E : ℝ) : (pick t E).map Fin.val = (pick t' E).map Fin.val := by
  subst hM
  rw [show t = t' from funext fun i => h i i rfl]

lemma tabN_inj {M M' : ℕ} (hM : M = M') {t : Fin M → Option (ℝ × ℝ)} {t' : Fin M' → Option (ℝ × ℝ)} (h : tabN t = tabN t') :
    ∀ i i', i.val = i'.val → t i = t' i' := fun i i' hi => by
  subst hM
  have := congrFun h i.val
  unfold tabN at this
  rw [dite_eq_left i.2, dite_eq_left i.2] at this
  rw [← Fin.ext hi]; exact this

variable {ω : Replies ctx} {ω' : Replies ctx'}

lemma SameTab.start (h : SameTab ω ω') (E : ℝ) : AdE (startAddr ctx E) (startAddr ctx' E) := by
  refine ⟨?_, fun j => ?_⟩
  · have h1 := pick_two h.mi (t := initIvl ctx) (t' := initIvl ctx') (fun i i' hi => by unfold initIvl; rw [h.init i i' hi]) E
    unfold startAddr
    cases h2 : pick (initIvl ctx) E <;> cases h3 : pick (initIvl ctx') E <;> rw [h2, h3] at h1 <;> simp_all
  · unfold slot startAddr; dsimp only; split_ifs <;> rfl

lemma SameTab.child (h : SameTab ω ω') {a : Addr ctx} {a' : Addr ctx'} (ha : AdE a a') (E : ℝ) :
    (childSlot ctx (richRun ctx a ctx.N ω) E).map Fin.val = (childSlot ctx' (richRun ctx' a' ctx'.N ω') E).map Fin.val := by
  obtain ⟨h1, -, h2⟩ := h.run a a' ha
  unfold childSlot
  rw [h1]
  split_ifs
  · cases h3 : (richRun ctx a ctx.N ω).exitExcl with
    | none =>
      rw [h3] at h2
      rw [Option.map_eq_none_iff.1 h2.symm]; rfl
    | some t =>
      rw [h3] at h2
      obtain ⟨t', h4, h5⟩ := Option.map_eq_some_iff.1 h2.symm
      rw [h4]
      exact pick_two h.mc (tabN_inj h.mc h5.symm) E
  · rfl

lemma set_two {a : Addr ctx} {a' : Addr ctx'} (hJ : ctx.J_max = ctx'.J_max) (ha : AdE a a') (m : ℕ) {o : Option (Fin ctx.M_child)}
    {o' : Option (Fin ctx'.M_child)} (h : o.map Fin.val = o'.map Fin.val) : AdE (setSlot ctx a m o) (setSlot ctx' a' m o') := by
  cases o <;> cases o' <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at h
  · exact ha
  · rename_i i i'
    refine ⟨ha.1, fun j => ?_⟩
    have h1 := ha.2 j
    unfold slot setSlot at *
    dsimp only
    by_cases hj : j < ctx.J_max
    · have hj' : j < ctx'.J_max := hJ ▸ hj
      rw [dite_eq_left hj, dite_eq_left hj'] at h1 ⊢
      split_ifs
      · exact h
      · exact h1
    · rw [dite_eq_right hj, dite_eq_right (hJ ▸ hj)]

/-- **The same followed addresses.** -/
theorem SameTab.addr (h : SameTab ω ω') (E : ℝ) : AdE (heatAddr ctx ω E) (heatAddr ctx' ω' E) := by
  unfold heatAddr
  rw [h.jm]
  induction ctx'.J_max with
  | zero => exact h.start E
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    unfold nextAddr at ih ⊢
    rw [(h.run _ _ ih).2.1]
    exact set_two h.jm ih _ (h.child ih E)

/-- **The same energy cuts.** -/
theorem SameTab.cuts (h : SameTab ω ω') : heatCuts ctx ω = heatCuts ctx' ω' := by
  ext c
  rw [mem_heatCuts, mem_heatCuts, h.lo, h.hi]
  refine and_congr Iff.rfl (not_congr ?_)
  unfold LocConst
  exact eventually_congr (Eventually.of_forall fun E => (h.addr E).eq_iff h.jm (h.addr c))

end Two

/-! ## Codes of addresses -/

/-- Address with given numbers. -/
def ofA {L : ℕ} [NeZero L] (ctx : HeatExecCtx L) {Mi J Mc : ℕ} (c : Fin Mi × (Fin J → Fin Mc)) : Addr ctx :=
  (⟨min c.1.val (ctx.M_init - 1), by have : 0 < ctx.M_init := Nat.succ_pos _; omega⟩,
    fun j => ⟨min (if h : j.val < J then (c.2 ⟨j.val, h⟩).val else 0) (ctx.M_child - 1), by have : 0 < ctx.M_child := Nat.succ_pos _; omega⟩)

lemma ofA_surj {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} {Mi J Mc : ℕ} (h1 : ctx.M_init = Mi) (h2 : ctx.J_max = J) (h3 : ctx.M_child = Mc)
    (a : Addr ctx) : ∃ c : Fin Mi × (Fin J → Fin Mc), c.1.val = a.1.val ∧ ∀ (j : ℕ) (h : j < J), (c.2 ⟨j, h⟩).val = slot a j := by
  subst h1 h2 h3
  exact ⟨a, rfl, fun j h => by unfold slot; rw [dite_eq_left h]⟩

lemma ofA_eq {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} {Mi J Mc : ℕ} (h2 : ctx.J_max = J) {a : Addr ctx} {c : Fin Mi × (Fin J → Fin Mc)}
    (h : c.1.val = a.1.val ∧ ∀ (j : ℕ) (h : j < J), (c.2 ⟨j, h⟩).val = slot a j) : ofA ctx c = a := by
  subst h2
  refine Prod.ext (Fin.ext ?_) (funext fun j => Fin.ext ?_)
  · change min c.1.val _ = _
    have := a.1.2
    rw [h.1]; omega
  · change min (if h : j.val < ctx.J_max then (c.2 ⟨j.val, h⟩).val else 0) _ = _
    have h4 := h.2 j.val j.2
    unfold slot at h4
    rw [dite_eq_left j.2] at h4 ⊢
    have := (a.2 j).2
    rw [h4]
    change min (a.2 j).val _ = _
    omega

omit [∀ κ x, NeZero (L κ x)] in
/-- Finite families of eventually constant objects. -/
lemma Fix.pi {ι α : Type*} [Finite ι] {F : ι → ℝ → X → α} (h : ∀ i, Fix l C (F i)) : Fix l C fun κ x i => F i κ x := by
  choose B D hB hD h1 using h
  refine ⟨⋃ i, B i, Set.univ.pi D, countable_iUnion hB, Set.countable_univ_pi hD, fun κ hκ hn => ?_⟩
  choose y hy h2 using fun i => h1 i κ hκ fun h => hn (mem_iUnion.2 ⟨i, h⟩)
  exact ⟨y, fun i _ => hy i, (eventually_all.2 h2).mono fun x q => funext q⟩

section Final

variable [∀ κ, NeBot (l κ)]

omit [Fintype n] [DecidableEq n] [∀ κ, NeBot (l κ)] in
/-- Numbers of an address with fixed code. -/
lemma stable_ofA (hc : TCtx l C ctx e a₀ b₀) {Mi J Mc : ℕ} (c : Fin Mi × (Fin J → Fin Mc)) :
    (StableOn l C fun κ x => (ofA (ctx κ x) c).1.val) ∧ ∀ j, StableOn l C fun κ x => slot (ofA (ctx κ x) c) j :=
  ⟨hc.Mi.map fun m => min c.1.val (m - 1), fun j => ((hc.J.prodMk hc.Mc).map fun p =>
    if j < p.1 then min (if h : j < J then (c.2 ⟨j, h⟩).val else 0) (p.2 - 1) else 0).congr fun κ _ => Eventually.of_forall fun x => by
      unfold slot
      by_cases q : j < (ctx κ x).J_max
      · rw [dite_eq_left q, ite_eq_left q]; rfl
      · rw [dite_eq_right q, ite_eq_right q]⟩

variable {ω : ∀ κ x, Replies (ctx κ x)}

/-- **All contexts of the family have eventually the same tables**, up to countably many factors and countably many classes. -/
theorem same_tab {Q : Set ℝ → Prop} (hQ : Loc Q) (hc : TCtx l C ctx e a₀ b₀) (hω : StableOn l C fun κ x => repC (e κ x) (ω κ x))
    (h : ∀ C' ⊆ C, (∃ P : ℝ → X → Prop, (∀ κ ∈ C', ∀ᶠ x in l κ, P κ x) ∧
      ∀ κ ∈ C', ∀ κ' ∈ C', ∀ x x', P κ x → P κ' x' → SameTab (ω κ x) (ω κ' x')) → Q C') : Q C := by
  refine hQ.cases ((hc.Mi.prodMk hc.Mc).prodMk (hc.J.prodMk hc.N)) fun v C1 h1 hv => ?_
  obtain ⟨⟨Mi, Mc⟩, J, N⟩ := v
  have hc1 := hc.mono h1
  have hrun := fun c : Fin Mi × (Fin J → Fin Mc) => tc_run hc1 (stable_ofA hc1 c).1 (stable_ofA hc1 c).2 (hω.mono h1) N
  refine hQ.casesF ((fix_init hc1).prodMk (Fix.pi fun c => (hrun c).status.fix.prodMk ((hrun c).level.fix.prodMk (hrun c).exit)))
    fun T C2 h2 hT => ?_
  refine h C2 (h2.trans h1) ⟨fun κ x => ((((ctx κ x).M_init, (ctx κ x).M_child), (ctx κ x).J_max, (ctx κ x).N) = ((Mi, Mc), J, N)) ∧
    ((ctx κ x).D.E_lo = a₀ ∧ (ctx κ x).D.E_hi = b₀) ∧ (fun (i : ℕ) => GridCells.gcell (InitOK (ctx κ x).D) a₀ b₀ i, fun c : Fin Mi × (Fin J → Fin Mc) =>
      ((richRun (ctx κ x) (ofA (ctx κ x) c) N (ω κ x)).status, (richRun (ctx κ x) (ofA (ctx κ x) c) N (ω κ x)).level,
        (richRun (ctx κ x) (ofA (ctx κ x) c) N (ω κ x)).exitExcl.map tabN)) = T, fun κ hκ => ?_, ?_⟩
  · filter_upwards [hv κ (h2 hκ), hT κ hκ, hc1.lo κ (h2 hκ), hc1.hi κ (h2 hκ)] with x q1 q2 q3 q4
    exact ⟨q1, ⟨q3, q4⟩, q2⟩
  · rintro κ - κ' - x x' ⟨q1, q2, q3⟩ ⟨q1', q2', q3'⟩
    simp only [Prod.mk.injEq] at q1 q1'
    have q4 := q3.trans q3'.symm
    have q5 := congrArg Prod.fst q4
    have q6 := congrArg Prod.snd q4
    dsimp only at q5 q6
    refine ⟨q1.1.1.trans q1'.1.1.symm, q1.1.2.trans q1'.1.2.symm, q1.2.1.trans q1'.2.1.symm, q2.1.trans q2'.1.symm, q2.2.trans q2'.2.symm,
      fun i i' hi => ?_, fun a a' ha => ?_⟩
    · change GridCells.gcell (InitOK (ctx κ x).D) (ctx κ x).D.E_lo (ctx κ x).D.E_hi i.val =
        GridCells.gcell (InitOK (ctx κ' x').D) (ctx κ' x').D.E_lo (ctx κ' x').D.E_hi i'.val
      rw [q2.1, q2.2, q2'.1, q2'.2, hi]
      exact congrFun q5 i'.val
    · obtain ⟨c, hc'⟩ := ofA_surj q1.1.1 q1.2.1 q1.1.2 a
      have e1 := ofA_eq q1.2.1 hc'
      have e2 := ofA_eq (a := a') q1'.2.1 (c := c) ⟨hc'.1.trans ha.1, fun j h => (hc'.2 j h).trans (ha.2 j)⟩
      have q7 := congrFun q6 c
      simp only [Prod.mk.injEq] at q7
      rw [e1, e2] at q7
      rw [q1.2.2, q1'.2.2]
      exact q7

/-- **The energy cuts are eventually constant.** -/
theorem heatCuts_fix (hc : TCtx l C ctx e a₀ b₀) (hω : StableOn l C fun κ x => repC (e κ x) (ω κ x)) :
    Fix l C fun κ x => heatCuts (ctx κ x) (ω κ x) := by
  refine same_tab (loc_fix _) hc hω fun C1 h1 ⟨P, h2, h3⟩ => ?_
  rcases C1.eq_empty_or_nonempty with rfl | ⟨κ₀, h0⟩
  · exact .of_eq ∅ fun κ hκ => absurd hκ (notMem_empty κ)
  · obtain ⟨x₀, hx⟩ := (h2 κ₀ h0).exists
    exact .of_eq (heatCuts (ctx κ₀ x₀) (ω κ₀ x₀)) fun κ hκ => (h2 κ hκ).mono fun x q => (h3 κ hκ κ₀ h0 x x₀ q hx).cuts

/-- **The final state at a fixed energy is tame.** -/
theorem tc_final (hc : TCtx l C ctx e a₀ b₀) (hω : StableOn l C fun κ x => repC (e κ x) (ω κ x)) (E : ℝ) :
    TC l C fun κ x => pullSt (e κ x) (heatFinal (ctx κ x) (ω κ x) E) := by
  refine same_tab (loc_TC _) hc hω fun C1 h1 ⟨P, h2, h3⟩ => ?_
  rcases C1.eq_empty_or_nonempty with rfl | ⟨κ₀, h0⟩
  · exact (tc_dead (hc.mono h1)).congr fun κ hκ => absurd hκ (notMem_empty κ)
  obtain ⟨x₀, hx⟩ := (h2 κ₀ h0).exists
  have h4 := fun κ hκ => (h2 κ hκ).mono fun x q => (h3 κ hκ κ₀ h0 x x₀ q hx).addr E
  have hc1 := hc.mono h1
  refine (loc_TC _).cases hc1.N fun N C2 g1 hN => ?_
  refine ((tc_run hc1 (a := fun κ x => heatAddr (ctx κ x) (ω κ x) E) (stable_of_eq _ fun κ hκ => (h4 κ hκ).mono fun x q => q.1)
    (fun j => stable_of_eq _ fun κ hκ => (h4 κ hκ).mono fun x q => q.2 j) (hω.mono h1) N).mono g1).congr fun κ hκ => (hN κ hκ).mono fun x q => ?_
  unfold heatFinal
  rw [q]

end Final

end

end Anderson3D.PrefixLim
