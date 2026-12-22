import Anderson3D.PrefixLimHeat
import Anderson3D.PrefixLimLoc

/-!
# States of a heat box in the chart

* `CS n` : the part of a heat state that the later steps read, in the chart; `pullSt e r` : this part of the state `r`.
* `TC l C c` : a family of such states is tame: discrete entries are stable, cell data are fixed, matrices and vectors converge.
  `loc_TC` : case distinctions are allowed in proofs of `TC`.
* `Wk r` : what the state needs for invertible operators: potential, read set, inverse. It follows from `RichInvariant` (`Wk.of_rich`), and
  gives the box operators `Wk.isBox`, `Wk.isBox_sharp`.
* `TCtx` : the hypotheses on the context along the limit: stable geometry and sizes, convergent potentials and clocks.
* `TC.score_data` : the workhorse for the scores: the masks may be taken as constant, the scores are `scoreC`, and the limit has an
  invertible `G` and a damped core.
-/

namespace Anderson3D.PrefixLim

open Filter Topology Set Matrix
open scoped ComplexOrder
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.PrefixTree Anderson3D.HeatExec Anderson3D.AdaptiveHeat
open Anderson3D.HeatScores Anderson3D.HeatDynamics
open AndersonTools AndersonTools.Traces AndersonTools.Freedman

noncomputable section

/-- Heat state in a chart. -/
structure CS (n : Type*) where
  status : HeatStopStatus
  read : Finset n
  piv : Option n
  queue : List (n × ℕ)
  level : ℕ
  extra : Bool
  revC : Finset n
  eC : ℕ
  eR : ℕ
  lo : ℝ
  hi : ℝ
  rho : ℝ
  E : ℝ
  exit : Option (ℕ → Option (ℝ × ℝ))
  y : n → ℂ
  G : Matrix n n ℂ
  tau : ℝ
  beta : ℝ
  pd : ℝ
  hist : Matrix n n ℂ

instance : Countable HeatStopStatus :=
  Function.Injective.countable (f := fun s : HeatStopStatus => match s with
    | .active => 0 | .completed => 1 | .deadBranch => 2 | .spatialFail => 3 | .numFail => (4 : ℕ)) fun a b h => by
    cases a <;> cases b <;> simp_all

variable {n : Type*}

section TC

variable {X : Type*} {l : ℝ → Filter X} {C C' : Set ℝ}

/-- **Tame families of heat states.** -/
structure TC (l : ℝ → Filter X) (C : Set ℝ) (c : ℝ → X → CS n) : Prop where
  status : StableOn l C fun κ x => (c κ x).status
  read : StableOn l C fun κ x => (c κ x).read
  piv : StableOn l C fun κ x => (c κ x).piv
  queue : StableOn l C fun κ x => (c κ x).queue
  level : StableOn l C fun κ x => (c κ x).level
  extra : StableOn l C fun κ x => (c κ x).extra
  revC : StableOn l C fun κ x => (c κ x).revC
  eC : StableOn l C fun κ x => (c κ x).eC
  eR : StableOn l C fun κ x => (c κ x).eR
  cell : Fix l C fun κ x => ((c κ x).lo, (c κ x).hi, (c κ x).rho, (c κ x).E)
  exit : Fix l C fun κ x => (c κ x).exit
  y : TameOn l C fun κ x => (c κ x).y
  G : TameOn l C fun κ x => (c κ x).G
  tau : TameOn l C fun κ x => (c κ x).tau
  beta : TameOn l C fun κ x => (c κ x).beta
  pd : TameOn l C fun κ x => (c κ x).pd
  hist : TameOn l C fun κ x => (c κ x).hist
  rpos : CE C fun κ => ∃ a > 0, ∀ᶠ x in l κ, a ≤ (c κ x).rho
  tpos : CE C fun κ => ∃ a > 0, ∀ᶠ x in l κ, a ≤ (c κ x).tau
  bnn : CE C fun κ => ∀ᶠ x in l κ, 0 ≤ (c κ x).beta

lemma loc_TC (c : ℝ → X → CS n) : Loc fun C => TC l C c where
  mono hC h := ⟨(loc_stable _).mono hC h.status,
    (loc_stable _).mono hC h.read,
    (loc_stable _).mono hC h.piv,
    (loc_stable _).mono hC h.queue,
    (loc_stable _).mono hC h.level,
    (loc_stable _).mono hC h.extra,
    (loc_stable _).mono hC h.revC,
    (loc_stable _).mono hC h.eC,
    (loc_stable _).mono hC h.eR,
    (loc_fix _).mono hC h.cell,
    (loc_fix _).mono hC h.exit,
    (loc_tame _).mono hC h.y,
    (loc_tame _).mono hC h.G,
    (loc_tame _).mono hC h.tau,
    (loc_tame _).mono hC h.beta,
    (loc_tame _).mono hC h.pd,
    (loc_tame _).mono hC h.hist,
    (loc_ce _).mono hC h.rpos,
    (loc_ce _).mono hC h.tpos,
    (loc_ce _).mono hC h.bnn⟩
  union f h := ⟨(loc_stable _).union f fun k => (h k).status,
    (loc_stable _).union f fun k => (h k).read,
    (loc_stable _).union f fun k => (h k).piv,
    (loc_stable _).union f fun k => (h k).queue,
    (loc_stable _).union f fun k => (h k).level,
    (loc_stable _).union f fun k => (h k).extra,
    (loc_stable _).union f fun k => (h k).revC,
    (loc_stable _).union f fun k => (h k).eC,
    (loc_stable _).union f fun k => (h k).eR,
    (loc_fix _).union f fun k => (h k).cell,
    (loc_fix _).union f fun k => (h k).exit,
    (loc_tame _).union f fun k => (h k).y,
    (loc_tame _).union f fun k => (h k).G,
    (loc_tame _).union f fun k => (h k).tau,
    (loc_tame _).union f fun k => (h k).beta,
    (loc_tame _).union f fun k => (h k).pd,
    (loc_tame _).union f fun k => (h k).hist,
    (loc_ce _).union f fun k => (h k).rpos,
    (loc_ce _).union f fun k => (h k).tpos,
    (loc_ce _).union f fun k => (h k).bnn⟩
  ctbl hB := ⟨(loc_stable _).ctbl hB, (loc_stable _).ctbl hB, (loc_stable _).ctbl hB, (loc_stable _).ctbl hB, (loc_stable _).ctbl hB, (loc_stable _).ctbl hB, (loc_stable _).ctbl hB, (loc_stable _).ctbl hB, (loc_stable _).ctbl hB, (loc_fix _).ctbl hB, (loc_fix _).ctbl hB, (loc_tame _).ctbl hB, (loc_tame _).ctbl hB, (loc_tame _).ctbl hB, (loc_tame _).ctbl hB, (loc_tame _).ctbl hB, (loc_tame _).ctbl hB, (loc_ce _).ctbl hB, (loc_ce _).ctbl hB, (loc_ce _).ctbl hB⟩

lemma TC.mono {c : ℝ → X → CS n} (h : TC l C c) (hC : C' ⊆ C) : TC l C' c := (loc_TC c).mono hC h

lemma ev_congr {α : Type*} (g : CS n → α) {c c' : ℝ → X → CS n} (he : ∀ κ ∈ C, ∀ᶠ x in l κ, c κ x = c' κ x) :
    ∀ κ ∈ C, ∀ᶠ x in l κ, g (c κ x) = g (c' κ x) := fun κ hκ => (he κ hκ).mono fun _ hx => congrArg g hx

lemma TC.congr {c c' : ℝ → X → CS n} (h : TC l C c) (he : ∀ κ ∈ C, ∀ᶠ x in l κ, c κ x = c' κ x) : TC l C c' := by
  exact ⟨h.status.congr (ev_congr (CS.status) he), h.read.congr (ev_congr (CS.read) he), h.piv.congr (ev_congr (CS.piv) he), h.queue.congr (ev_congr (CS.queue) he), h.level.congr (ev_congr (CS.level) he), h.extra.congr (ev_congr (CS.extra) he), h.revC.congr (ev_congr (CS.revC) he), h.eC.congr (ev_congr (CS.eC) he), h.eR.congr (ev_congr (CS.eR) he), h.cell.congr (ev_congr (fun c => (c.lo, c.hi, c.rho, c.E)) he), h.exit.congr (ev_congr (CS.exit) he), h.y.congr (ev_congr (CS.y) he), h.G.congr (ev_congr (CS.G) he), h.tau.congr (ev_congr (CS.tau) he), h.beta.congr (ev_congr (CS.beta) he), h.pd.congr (ev_congr (CS.pd) he), h.hist.congr (ev_congr (CS.hist) he), h.rpos.imp fun κ hκ ⟨a, h0, h2⟩ => ⟨a, h0, by filter_upwards [h2, he κ hκ] with x h3 h4; rwa [← h4]⟩, h.tpos.imp fun κ hκ ⟨a, h0, h2⟩ => ⟨a, h0, by filter_upwards [h2, he κ hκ] with x h3 h4; rwa [← h4]⟩, h.bnn.imp fun κ hκ h2 => by filter_upwards [h2, he κ hκ] with x h3 h4; rwa [← h4]⟩

end TC

/-! ## The chart of a state -/

section Pull

variable {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} (e : n ≃ {z // z ∈ ctx.D.inp.Q})

/-- Exterior coordinates in the chart. -/
def pe : {x // x ∈ ctx.D.extCoords} ↪ n where
  toFun x := e.symm (extInQ ctx.D x)
  inj' _ _ h := Subtype.ext (congrArg (fun z : {z // z ∈ ctx.D.inp.Q} => z.1) (e.symm.injective h))

lemma e_pe (x : {x // x ∈ ctx.D.extCoords}) : e (pe e x) = extInQ ctx.D x := e.apply_symm_apply _

lemma e_pe_val (x : {x // x ∈ ctx.D.extCoords}) : (e (pe e x)).1 = x.1 := by rw [e_pe]; rfl

lemma pe_eq {i : n} (h : (e i).1 ∈ ctx.D.extCoords) : pe e ⟨(e i).1, h⟩ = i := e.symm_apply_apply i

/-- Table of intervals, indexed by numbers. -/
def tabN {M : ℕ} (t : Fin M → Option (ℝ × ℝ)) (i : ℕ) : Option (ℝ × ℝ) := if h : i < M then t ⟨i, h⟩ else none

/-- **State in the chart.** -/
def pullSt (r : RichHeatState ctx) : CS n where
  status := r.status
  read := r.readSet.map (pe e)
  piv := r.nextPivot.map (pe e)
  queue := r.queue.map (Prod.map (pe e) id)
  level := r.level
  extra := r.isExtra
  revC := r.revCenters.map (pe e)
  eC := r.extraCount
  eR := r.extraRevCount
  lo := r.cellLo
  hi := r.cellHi
  rho := r.rho0
  E := r.E_cur
  exit := r.exitExcl.map tabN
  y i := r.yCur (e i).1
  G := r.G_full.submatrix e e
  tau := r.tau
  beta := r.beta
  pd := r.primDefectSq
  hist := Matrix.of fun i j => if h : (e j).1 ∈ ctx.D.extCoords then r.histH (e i) ⟨(e j).1, h⟩ else 0

lemma mem_read_pullSt {r : RichHeatState ctx} {i : n} : i ∈ (pullSt e r).read ↔ (e i).1 ∈ r.T_ext := by
  change i ∈ r.readSet.map (pe e) ↔ _
  unfold RichHeatState.T_ext
  rw [Finset.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (e_pe_val e x).symm⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, e.symm_apply_eq.2 (Subtype.ext h)⟩

end Pull

/-! ## Weak invariant -/

section Weak

variable {L : ℕ} [NeZero L] {ctx : HeatExecCtx L}

/-- Potential, read set and inverse of a state. -/
structure Wk (r : RichHeatState ctx) : Prop where
  card : (r.T_ext.card : ℝ) ≤ ctx.D.inp.t ^ (-(1 + ehPar))
  loc : ∀ x ∈ r.T_ext, ∃ b ∈ ctx.D.inp.B, (torusL1Dist L x b : ℝ) ≤ ctx.D.inp.t ^ (-4 : ℝ)
  out : ∀ x, x ∉ r.T_ext → r.yCur x = ctx.D.inp.y0 x
  im : ∀ x ∈ r.T_ext, (r.yCur x).im = 0
  inv : cutSchrodingerMat L ctx.D.inp.Q r.yCur r.E_cur * r.G_full = 1

lemma Wk.of_rich {r : RichHeatState ctx} (hr : RichInvariant ctx r) (hnd : r.status ≠ .deadBranch) : Wk r :=
  ⟨hr.hT_card, hr.hT_loc, hr.hy_out, fun x hx => (hr.hy_T x hx).2, (hr.hinv hnd).1⟩

variable {r : RichHeatState ctx}

lemma T_sub (r : RichHeatState ctx) : r.T_ext ⊆ ctx.D.extCoords := fun x hx => by
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hx; exact z.2

lemma T_subA (r : RichHeatState ctx) : r.T_ext ⊆ ctx.D.inp.A0 := fun _ hx =>
  (Finset.mem_filter.1 (Finset.mem_sdiff.1 (T_sub r hx)).1).1

lemma T_disj (r : RichHeatState ctx) {b : Torus3D L} (hb : b ∈ ctx.D.inp.B) : b ∉ r.T_ext := fun h =>
  (Finset.mem_sdiff.1 (T_sub r h)).2 hb

lemma Wk.core_damp (hw : Wk r) {b : Torus3D L} (hb : b ∈ ctx.D.inp.B) : ctx.D.c_D * ctx.D.inp.t ≤ -(r.yCur b).im := by
  rw [hw.out b (T_disj r hb)]; exact (ctx.D.hdamp_A0 b (ctx.D.inp.hB_sub_A0 hb)).1

lemma Wk.card' (hw : Wk r) : (r.T_ext.card : ℝ) ≤ ctx.D.inp.t ^ (-(103 / 100 : ℝ)) :=
  hw.card.trans (Real.rpow_le_rpow_of_exponent_ge ctx.D.inp.ht_pos (ctx.ht_ok.1.1.trans (by norm_num))
    (by unfold ehPar; norm_num))

lemma Wk.isBox [DecidableEq n] (hw : Wk r) (e : n ≃ {x // x ∈ ctx.D.inp.Q}) (E : ℝ) :
    IsBox (ctx.D.c_D * ctx.D.inp.t) ((cutSchrodingerMat L ctx.D.inp.Q r.yCur E).submatrix e e) := by
  refine isBox_heat ctx.D ctx.ht_ok.1 r.T_ext (T_subA r) ?_ hw.loc _ (fun x hx h => ?_) (fun x hx => ?_) e E
  · have := hw.card'
    have := Real.rpow_pos_of_pos ctx.D.inp.ht_pos (-(103 / 100 : ℝ))
    linarith
  · by_cases hT : x ∈ r.T_ext
    · exact hw.im x hT
    · rw [hw.out x hT]; exact ctx.D.hreal_T0 x hx fun h' => h (Finset.mem_sdiff.2 ⟨h', hT⟩)
  · rw [hw.out x (Finset.mem_sdiff.1 hx).2]; exact (ctx.D.hdamp_A0 x (Finset.mem_sdiff.1 hx).1).1

lemma Wk.isBox_sharp [DecidableEq n] (hw : Wk r) (e : n ≃ {x // x ∈ ctx.D.inp.Q}) (E : ℝ) :
    IsBox (ctx.D.c_D * ctx.D.inp.t) ((cutSchrodingerMat L ctx.D.inp.Q (ctx.ySharpOf r.yCur) E).submatrix e e) := by
  have ht0 := ctx.D.inp.ht_pos
  have ht1 : ctx.D.inp.t ≤ 1 := ctx.ht_ok.1.1.trans (by norm_num)
  refine isBox_heat ctx.D ctx.ht_ok.1 (ctx.D.inp.B ∪ r.T_ext) (Finset.union_subset ctx.D.inp.hB_sub_A0 (T_subA r)) ?_ ?_ _
    (fun x hx h => ?_) (fun x hx => ?_) e E
  · have h1 : ((ctx.D.inp.B ∪ r.T_ext).card : ℝ) ≤ (ctx.D.inp.B.card : ℝ) + (r.T_ext.card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have h2 : ctx.D.inp.t ^ (-nuPar) ≤ ctx.D.inp.t ^ (-(103 / 100 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold nuPar; norm_num)
    linarith [ctx.D.inp.hB_card, hw.card']
  · intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨x, h, by rw [torusL1Dist_self, Nat.cast_zero]; exact Real.rpow_nonneg ht0.le _⟩
    · exact hw.loc x h
  · unfold HeatExecCtx.ySharpOf
    split_ifs with hB
    · exact Complex.ofReal_im _
    · by_cases hT : x ∈ r.T_ext
      · exact hw.im x hT
      · rw [hw.out x hT]
        exact ctx.D.hreal_T0 x hx fun h' => h (Finset.mem_sdiff.2 ⟨h', fun h3 => (Finset.mem_union.1 h3).elim hB hT⟩)
  · have h1 := Finset.mem_sdiff.1 hx
    unfold HeatExecCtx.ySharpOf
    rw [ite_eq_right fun h => h1.2 (Finset.mem_union_left _ h), hw.out x fun h => h1.2 (Finset.mem_union_right _ h)]
    exact (ctx.D.hdamp_A0 x h1.1).1

end Weak

/-! ## The context along the limit -/

section Family

variable {X : Type*} {l : ℝ → Filter X} {C C' : Set ℝ} {L : ℝ → X → ℕ} [∀ κ x, NeZero (L κ x)]

/-- **Hypotheses on the context.** The energy cell is `[a₀, b₀]`. Sizes enter through the numbers and comparisons that the run uses. -/
structure TCtx (l : ℝ → Filter X) (C : Set ℝ) (ctx : ∀ κ x, HeatExecCtx (L κ x)) (e : ∀ κ x, n ≃ {z // z ∈ (ctx κ x).D.inp.Q})
    (a₀ b₀ : ℝ) : Prop where
  sub : C ⊆ Ioi 0
  fac : ∀ κ ∈ C, ∀ᶠ x in l κ, (ctx κ x).D.inp.κ.val = κ
  lo : ∀ κ ∈ C, ∀ᶠ x in l κ, (ctx κ x).D.E_lo = a₀
  hi : ∀ κ ∈ C, ∀ᶠ x in l κ, (ctx κ x).D.E_hi = b₀
  t : TameOn l C fun κ x => (ctx κ x).D.inp.t
  t0 : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, c ≤ (ctx κ x).D.inp.t
  cD : ∀ κ ∈ C, ∃ c > 0, ∀ᶠ x in l κ, c ≤ (ctx κ x).D.c_D * (ctx κ x).D.inp.t
  lam : TameOn l C fun κ x => (ctx κ x).D.inp.lam
  tf : TameOn l C fun κ x => (ctx κ x).D.inp.t_f
  Ab : TameOn l C fun κ x => (ctx κ x).D.inp.A_bound
  y0 : ∀ i, TameOn l C fun κ x => (ctx κ x).D.inp.y0 (e κ x i).1
  bx : ∀ i, TameOn l C fun κ x => (ctx κ x).D.inp.b_ext (e κ x i).1
  rx : ∀ i, TameOn l C fun κ x => (ctx κ x).D.inp.r_ext (e κ x i).1
  yc : ∀ i, TameOn l C fun κ x => (ctx κ x).D.y_core_fin (e κ x i).1
  adj : StableOn l C fun κ x => adjC (e κ x)
  dist : ∀ i j, StableOn l C fun κ x => torusL1Dist (L κ x) (e κ x i).1 (e κ x j).1
  A : StableOn l C fun κ x => tabC (e κ x) (ctx κ x).D.inp.A0
  B : StableOn l C fun κ x => tabC (e κ x) (ctx κ x).D.inp.B
  K : StableOn l C fun κ x => tabC (e κ x) (heatNearSet (ctx κ x).D.inp)
  ord : StableOn l C fun κ x => (ctx κ x).extCoordList.map (pe (e κ x))
  rev : ∀ i, StableOn l C fun κ x => decide ((e κ x i).1 ∈ (ctx κ x).D.extCoords ∧ 0 ≤ (ctx κ x).D.inp.b_ext (e κ x i).1)
  late : StableOn l C fun κ x => decide ((ctx κ x).D.inp.t ^ aPar < (ctx κ x).D.inp.lam)
  J : StableOn l C fun κ x => (ctx κ x).J_max
  N : StableOn l C fun κ x => (ctx κ x).N
  Mi : StableOn l C fun κ x => (ctx κ x).M_init
  Mc : StableOn l C fun κ x => (ctx κ x).M_child
  hop : StableOn l C fun κ x => Nat.ceil ((ctx κ x).D.inp.t ^ (-uPar))
  B0 : StableOn l C fun κ x => (ctx κ x).D.inp.B0
  s4 : ∀ m : ℕ, StableOn l C fun κ x => decide ((ctx κ x).D.inp.t ^ (-(4 / 1000 : ℝ)) ≤ (m : ℝ))
  s5 : ∀ m : ℕ, StableOn l C fun κ x => decide ((ctx κ x).D.inp.t ^ (-(5 / 1000 : ℝ)) ≤ (m : ℝ))
  s9 : ∀ m : ℕ, StableOn l C fun κ x => decide ((ctx κ x).D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) ≤ (m : ℝ))
  sr : ∀ m : ℕ, StableOn l C fun κ x => decide ((m : ℝ) ≤ 10 * (ctx κ x).D.inp.t ^ (-chiPar))
  sT : ∀ m : ℕ, StableOn l C fun κ x => decide ((m : ℝ) < (ctx κ x).D.inp.t ^ (-(1 + ehPar)))

variable {ctx : ∀ κ x, HeatExecCtx (L κ x)} {e : ∀ κ x, n ≃ {z // z ∈ (ctx κ x).D.inp.Q}} {a₀ b₀ : ℝ}

lemma TCtx.mono (h : TCtx l C ctx e a₀ b₀) (hC : C' ⊆ C) : TCtx l C' ctx e a₀ b₀ :=
  ⟨hC.trans h.sub, fun κ hκ => h.fac κ (hC hκ), fun κ hκ => h.lo κ (hC hκ), fun κ hκ => h.hi κ (hC hκ), h.t.mono hC,
    fun κ hκ => h.t0 κ (hC hκ), fun κ hκ => h.cD κ (hC hκ), h.lam.mono hC, h.tf.mono hC, h.Ab.mono hC, fun i => (h.y0 i).mono hC,
    fun i => (h.bx i).mono hC, fun i => (h.rx i).mono hC, fun i => (h.yc i).mono hC, h.adj.mono hC, fun i j => (h.dist i j).mono hC,
    h.A.mono hC, h.B.mono hC, h.K.mono hC, h.ord.mono hC, fun i => (h.rev i).mono hC, h.late.mono hC, h.J.mono hC, h.N.mono hC,
    h.Mi.mono hC, h.Mc.mono hC, h.hop.mono hC, h.B0.mono hC, fun m => (h.s4 m).mono hC, fun m => (h.s5 m).mono hC,
    fun m => (h.s9 m).mono hC, fun m => (h.sr m).mono hC, fun m => (h.sT m).mono hC⟩

/-- Powers of the clock stay above a positive number. -/
lemma TCtx.pow_low (h : TCtx l C ctx e a₀ b₀) (p : ℝ) {κ : ℝ} (hκ : κ ∈ C) : ∃ c > 0, ∀ᶠ x in l κ, c ≤ (ctx κ x).D.inp.t ^ p := by
  obtain ⟨c, h0, h1⟩ := h.t0 κ hκ
  have hc1 : 0 < min c 1 := lt_min h0 one_pos
  refine ⟨(min c 1) ^ |p|, Real.rpow_pos_of_pos hc1 _, h1.mono fun x hx => ?_⟩
  have h2 := (ctx κ x).D.inp.ht_pos
  have h3 := (ctx κ x).ht1
  rcases le_total 0 p with hp | hp
  · rw [abs_of_nonneg hp]; exact Real.rpow_le_rpow hc1.le ((min_le_left _ _).trans hx) hp
  · exact (Real.rpow_le_one hc1.le (min_le_right _ _) (abs_nonneg p)).trans
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h2 h3 hp)

lemma TCtx.pow [∀ κ, NeBot (l κ)] (h : TCtx l C ctx e a₀ b₀) (p : ℝ) : TameOn l C fun κ x => (ctx κ x).D.inp.t ^ p :=
  h.t.map (g := fun t => t ^ p) fun κ hκ y hy => by
    obtain ⟨c, h0, h1⟩ := h.t0 κ hκ
    exact Real.continuousAt_rpow_const _ _ (Or.inl (h0.trans_le (ge_of_tendsto hy h1)).ne')

omit [∀ κ x, NeZero (L κ x)] in
lemma not_zero_of_low {f : X → ℝ} {l₀ : Filter X} [NeBot l₀] {c : ℝ} (h0 : 0 < c) (h : ∀ᶠ x in l₀, c ≤ f x) :
    ¬ Tendsto f l₀ (𝓝 0) := fun h1 => absurd (ge_of_tendsto h1 h) (not_le.2 h0)

omit [∀ κ x, NeZero (L κ x)] in
lemma ce_tendsto {α : Type*} [TopologicalSpace α] {F : ℝ → X → α} (h : TameOn l C F) :
    CE C fun κ => ∃ y, Tendsto (F κ) (l κ) (𝓝 y) :=
  let ⟨B, _, hB, _, h1⟩ := h
  ⟨B, hB, fun κ hκ hn => let ⟨y, _, h2⟩ := h1 κ hκ hn; ⟨y, h2⟩⟩

variable [Fintype n] [DecidableEq n]

/-- **Data for the scores.** -/
theorem score_data [∀ κ, NeBot (l κ)] (hc : TCtx l C ctx e a₀ b₀) {r : ∀ κ x, RichHeatState (ctx κ x)}
    (h : TC l C fun κ x => pullSt (e κ x) (r κ x)) (hw : CE C fun κ => ∀ᶠ x in l κ, Wk (r κ x)) {Q : Set ℝ → Prop} (hQ : Loc Q)
    (h1 : ∀ C' ⊆ C, ∀ mR mB : n → Bool,
      (∀ κ ∈ C', ∀ᶠ x in l κ, (∀ β α, 0 ≤ β → 0 < α → ∀ i, (ctx κ x).safeRowScore (r κ x).T_ext (r κ x).yCur (r κ x).G_full β α
          (e κ x i) = scoreC mR mB (pullSt (e κ x) (r κ x)).y (pullSt (e κ x) (r κ x)).G β α i) ∧
        IsUnit (pullSt (e κ x) (r κ x)).G.det ∧ ∀ b, mB b = true → 0 < -((pullSt (e κ x) (r κ x)).y b).im) →
      (∀ κ ∈ C', ∃ y G, Tendsto (fun x => (pullSt (e κ x) (r κ x)).y) (l κ) (𝓝 y) ∧
        Tendsto (fun x => (pullSt (e κ x) (r κ x)).G) (l κ) (𝓝 G) ∧ IsUnit G.det ∧ ∀ b, mB b = true → 0 < -(y b).im) → Q C') :
    Q C := by
  refine hQ.ce hw fun C1 hC1 hw => hQ.ce ((ce_tendsto h.y).mono hC1) fun C2 hC2 hy =>
    hQ.ce ((ce_tendsto h.G).mono (hC2.trans hC1)) fun C3 hC3 hG => ?_
  have s3 := hC3.trans (hC2.trans hC1)
  refine hQ.cases (hc.adj.mono s3) fun A C4 hC4 hA => hQ.cases (hc.B.mono (hC4.trans s3)) fun mB C5 hC5 hB =>
    hQ.cases (hc.A.mono (hC5.trans (hC4.trans s3))) fun mA C6 hC6 hA0 => ?_
  have s6 := hC6.trans (hC5.trans hC4)
  refine hQ.cases (h.read.mono (s6.trans s3)) fun S C7 hC7 hS => hQ.casesF (h.cell.mono (hC7.trans (s6.trans s3))) fun v C8 hC8 hv => ?_
  have s8 := hC8.trans (hC7.trans s6)
  have key : ∀ κ ∈ C8, ∀ᶠ x in l κ, (M0 A (pullSt (e κ x) (r κ x)).y - (v.2.2.2 : ℂ) • 1) * (pullSt (e κ x) (r κ x)).G = 1 ∧
      ∀ b, mB b = true → (ctx κ x).D.c_D * (ctx κ x).D.inp.t ≤ -((pullSt (e κ x) (r κ x)).y b).im := fun κ hκ => by
    filter_upwards [hw κ (hC2 (hC3 (s8 hκ))), hA κ (hC5 (hC6 (hC7 (hC8 hκ)))), hB κ (hC6 (hC7 (hC8 hκ))), hv κ hκ] with x w1 w2 w3 w4
    refine ⟨?_, fun b hb => w1.core_damp ?_⟩
    · have h5 : (pullSt (e κ x) (r κ x)).E = v.2.2.2 := congrArg (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2) w4
      rw [← h5, ← w2]
      have h6 := mat_chart (e κ x) (r κ x).yCur (r κ x).E_cur
      refine (congrArg (· * _) h6.symm).trans ?_
      change (cutSchrodingerMat _ _ _ _).submatrix (e κ x) (e κ x) * (r κ x).G_full.submatrix (e κ x) (e κ x) = 1
      rw [Matrix.submatrix_mul_equiv, w1.inv, Matrix.submatrix_one_equiv]
    · rw [← w3] at hb; exact of_decide_eq_true hb
  refine h1 C8 (s8.trans s3) (fun i => mA i && !(mB i) && decide (i ∉ S)) mB (fun κ hκ => ?_) fun κ hκ => ?_
  · filter_upwards [hw κ (hC2 (hC3 (s8 hκ))), hB κ (hC6 (hC7 (hC8 hκ))), hA0 κ (hC7 (hC8 hκ)), hS κ (hC8 hκ), key κ hκ]
      with x w1 w2 w3 w4 w5
    have h5 : IsUnit (pullSt (e κ x) (r κ x)).G.det := Matrix.isUnit_det_of_left_inverse w5.1
    have h6 : ∀ b, mB b = true → 0 < -((pullSt (e κ x) (r κ x)).y b).im := fun b hb =>
      (mul_pos (ctx κ x).D.hcD_pos (ctx κ x).D.inp.ht_pos).trans_le (w5.2 b hb)
    refine ⟨fun β α hβ hα i => ?_, h5, h6⟩
    rw [score_chart (ctx κ x) (e κ x) _ _ _ h5 (fun b hb => (mul_pos (ctx κ x).D.hcD_pos (ctx κ x).D.inp.ht_pos).trans_le
      (w1.core_damp hb)) hβ hα, w2]
    refine congrArg (fun m => scoreC m mB _ _ β α i) (funext fun j => ?_)
    have h7 : j ∉ S ↔ ((e κ x) j).1 ∉ (r κ x).T_ext := by rw [← w4]; exact not_congr (mem_read_pullSt (e κ x))
    rw [← w2, ← w3]
    simp only [tabC, Finset.mem_sdiff, Finset.mem_union, h7, not_or, ← decide_not, ← Bool.decide_and, and_assoc]
  · obtain ⟨y, hy⟩ := hy κ (hC3 (s8 hκ))
    obtain ⟨G, hG⟩ := hG κ (s8 hκ)
    refine ⟨y, G, hy, hG, ?_, fun b hb => ?_⟩
    · have h5 : Continuous fun p : (n → ℂ) × Matrix n n ℂ => (M0 A p.1 - (v.2.2.2 : ℂ) • 1) * p.2 :=
        (((continuous_M0 A).comp continuous_fst).sub continuous_const).matrix_mul continuous_snd
      have h6 := (h5.tendsto (y, G)).comp (hy.prodMk_nhds hG)
      exact Matrix.isUnit_det_of_left_inverse
        (tendsto_nhds_unique h6 (tendsto_const_nhds.congr' ((key κ hκ).mono fun x hx => hx.1.symm)))
    · obtain ⟨c, h0, h2⟩ := hc.cD κ (s3 (s8 hκ))
      have h3 : Tendsto (fun x => -((pullSt (e κ x) (r κ x)).y b).im) (l κ) (𝓝 (-(y b).im)) :=
        ((show Continuous fun y : n → ℂ => -(y b).im from
          (Complex.continuous_im.comp (continuous_apply b)).neg).tendsto y).comp hy
      exact h0.trans_le (ge_of_tendsto h3 (by filter_upwards [h2, key κ hκ] with x a b'; exact a.trans (b'.2 b hb)))

end Family

end

end Anderson3D.PrefixLim
