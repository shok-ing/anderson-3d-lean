import Anderson3D.PrefixLimTab

/-!
# Tests, choice of a primary, and the levels near the limit

* `tame_G` : the stored inverse of a state with `Wk` converges as soon as potential and energy do.
* `stable_P1`, `stable_P2`, `stable_P4` : the three numerical tests are stable.
* `tc_select` : choice of a primary site.
* `tc_advance` : the recursion over the levels keeps states tame, for every amount of fuel.
-/

namespace Anderson3D.PrefixLim

open Filter Topology Set Matrix
open scoped ComplexOrder
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.PrefixTree Anderson3D.HeatExec Anderson3D.AdaptiveHeat
open Anderson3D.HeatScores Anderson3D.HeatDynamics Anderson3D.GapBIn Anderson3D.PrefixRule
open AndersonTools AndersonTools.Traces AndersonTools.Freedman

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]
  {X : Type*} {l : ℝ → Filter X} {C C' : Set ℝ} {L : ℝ → X → ℕ} [∀ κ x, NeZero (L κ x)]
  {ctx : ∀ κ x, HeatExecCtx (L κ x)} {e : ∀ κ x, n ≃ {z // z ∈ (ctx κ x).D.inp.Q}} {a₀ b₀ : ℝ}
  {r : ∀ κ x, RichHeatState (ctx κ x)}

/-! ## Weak invariant along the operations -/

section Weak

variable {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} {r s : RichHeatState ctx}

lemma Wk.congr (h : Wk r) (h1 : s.readSet = r.readSet) (h2 : s.yCur = r.yCur) (h3 : s.E_cur = r.E_cur) (h4 : s.G_full = r.G_full) :
    Wk s := by
  have h5 : s.T_ext = r.T_ext := by unfold RichHeatState.T_ext; rw [h1]
  exact ⟨by rw [h5]; exact h.card, by rw [h5]; exact h.loc, by rw [h5, h2]; exact h.out, by rw [h5, h2]; exact h.im,
    by rw [h2, h3, h4]; exact h.inv⟩

lemma Wk.child (h : Wk r) (p : ℝ × ℝ) (τ : ℝ) : Wk (advanceChildState ctx r p τ) := by
  refine ⟨h.card, h.loc, h.out, h.im, ?_⟩
  have h1 := (h.isBox (Equiv.refl _) ((p.1 + p.2) / 2)).isUnit (mul_pos ctx.D.hcD_pos ctx.D.inp.ht_pos) 0
  rw [Complex.ofReal_zero, zero_smul, sub_zero] at h1
  exact Matrix.mul_nonsing_inv _ h1

end Weak

/-! ## The stored inverse -/

/-- **The stored inverse converges** if potential and energy do. -/
theorem tame_G [∀ κ, NeBot (l κ)] (hc : TCtx l C ctx e a₀ b₀) (hy : TameOn l C fun κ x => (pullSt (e κ x) (r κ x)).y)
    (hE : TameOn l C fun κ x => (r κ x).E_cur) (hw : CE C fun κ => ∀ᶠ x in l κ, Wk (r κ x)) :
    TameOn l C fun κ x => (pullSt (e κ x) (r κ x)).G := by
  refine (loc_tame _).ce hw fun C1 h1 hw => ?_
  refine (tame_box_inv ((tame_Mc hc (y := fun κ x => (r κ x).yCur) hy).mono h1) (fun κ hκ => ?_) (hE.mono h1)).congr
    fun κ hκ => (hw κ hκ).mono fun x q => ?_
  · obtain ⟨c, h0, h2⟩ := hc.cD κ (h1 hκ)
    exact ⟨c, h0, by filter_upwards [hw κ hκ, h2] with x q1 q2; exact (q1.isBox (e κ x) 0).mono q2⟩
  · refine Matrix.inv_eq_right_inv ?_
    rw [← Mc_energy]
    change _ * (r κ x).G_full.submatrix (e κ x) (e κ x) = 1
    rw [Matrix.submatrix_mul_equiv, q.inv, Matrix.submatrix_one_equiv]

/-! ## Schedule -/

omit [Fintype n] [DecidableEq n] in
lemma sched_ok [∀ κ, NeBot (l κ)] (hc : TCtx l C ctx e a₀ b₀) {v : ℝ → X → ℕ} (hv : StableOn l C v) :
    TameOn l C (fun κ x => scheduleTau (ctx κ x).D.inp.t (v κ x + 1)) ∧
      CE C fun κ => ∃ a > 0, ∀ᶠ x in l κ, a ≤ scheduleTau (ctx κ x).D.inp.t (v κ x + 1) := by
  refine ((loc_tame _).and (loc_ce _)).cases hv fun m C1 h1 hm => ⟨?_, .of_forall fun κ hκ => ?_⟩
  · refine ((hc.t.mono h1).map_continuous (continuous_pow (64 * 2 ^ m))).congr fun κ hκ => (hm κ hκ).mono fun x q => ?_
    rw [q, scheduleTau_eq_pow _ _ (Nat.succ_pos m)]; rfl
  · obtain ⟨c, h0, h2⟩ := hc.t0 κ (h1 hκ)
    refine ⟨c ^ (64 * 2 ^ m), pow_pos h0 _, ?_⟩
    filter_upwards [hm κ hκ, h2] with x q q2
    rw [q, scheduleTau_eq_pow _ _ (Nat.succ_pos m)]
    exact pow_le_pow_left₀ h0.le q2 _

omit [Fintype n] [DecidableEq n] [∀ κ x, NeZero (L κ x)] in
lemma low_prod {f g : ℝ → X → ℝ} (h : CE C fun κ => ∃ a > 0, ∀ᶠ x in l κ, a ≤ f κ x) (h' : CE C fun κ => ∃ a > 0, ∀ᶠ x in l κ, a ≤ g κ x) :
    CE C fun κ => ∃ a > 0, ∀ᶠ x in l κ, a ≤ f κ x * g κ x :=
  (loc_ce _).ce h fun _ h1 h => (h'.mono h1).imp fun κ hκ ⟨b, hb, h2⟩ =>
    let ⟨a, ha, h3⟩ := h κ hκ
    ⟨a * b, mul_pos ha hb, by filter_upwards [h2, h3] with x q1 q2; exact mul_le_mul q2 q1 hb.le (ha.le.trans q2)⟩

/-! ## The numerical tests -/

section Tests

variable [∀ κ, NeBot (l κ)]

omit [DecidableEq n] in
/-- First test: decay of the inverse. -/
theorem stable_P1 (hc : TCtx l C ctx e a₀ b₀) (h : TameOn l C fun κ x => (pullSt (e κ x) (r κ x)).G) :
    StableOn l C fun κ x => checkP1 (ctx κ x) (r κ x).G_full := by
  classical
  have hg : Continuous fun p : ℕ × ℂ => (1 + (p.1 : ℝ)) ^ betaPar * ‖p.2‖ :=
    continuous_prod_of_discrete_left.2 fun d => (continuous_const.mul continuous_norm : Continuous fun z : ℂ => (1 + (d : ℝ)) ^ betaPar * ‖z‖)
  have h1 : ∀ i j : n, StableOn l C fun κ x => decide ((1 + (torusL1Dist (L κ x) (e κ x i).1 (e κ x j).1 : ℝ)) ^ betaPar *
      ‖(pullSt (e κ x) (r κ x)).G i j‖ ≤ κ * (2 * (ctx κ x).D.inp.A_bound)) := fun i j =>
    stableOn_le (((hc.dist i j).tame.prodMk (h.map_continuous (continuous_id.matrix_elem i j))).map_continuous hg)
      (hc.Ab.map_continuous (continuous_const.mul continuous_id)) fun κ _ q => not_zero_of_low (c := 2) two_pos
        (Eventually.of_forall fun x => by have := (ctx κ x).D.inp.hA_ge1; linarith) q.2
  refine ((hc.K.prodMk (StableOn.pi fun i => StableOn.pi fun j => h1 i j)).map
    fun p => decide (∀ i j, p.1 i = true → p.1 j = true → p.2 i j = true)).congr fun κ hκ => (hc.fac κ hκ).mono fun x q => ?_
  unfold checkP1
  refine decide_eq_decide.2 ?_
  rw [q]
  constructor
  · intro g i j hi hj
    obtain ⟨i, rfl⟩ := (e κ x).surjective i
    obtain ⟨j, rfl⟩ := (e κ x).surjective j
    exact of_decide_eq_true (g i j (decide_eq_true hi) (decide_eq_true hj))
  · exact fun g i j hi hj => decide_eq_true (g (e κ x i) (e κ x j) (of_decide_eq_true hi) (of_decide_eq_true hj))

/-- The frozen row in the chart. -/
def frC (mA : n → Bool) (S : Finset n) (t : ℝ) (G H : Matrix n n ℂ) (i j : n) : ℂ :=
  open Classical in
  if j ∈ S then H i j else if mA j = true then (Real.sqrt t : ℂ) * G i j else 0

omit [Fintype n] in
lemma frozen_chart {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} (e : n ≃ {z // z ∈ ctx.D.inp.Q}) (r : RichHeatState ctx) (i j : n) :
    r.frozenRow ctx (e i) (e j) = frC (tabC e ctx.D.inp.A0) (pullSt e r).read ctx.D.inp.t (pullSt e r).G (pullSt e r).hist i j := by
  classical
  have h0 := mem_read_pullSt e (r := r) (i := j)
  have hlive : (e j).1 ∉ r.T_ext → r.liveRow ctx (e i) (e j) = if tabC e ctx.D.inp.A0 j = true then
      (Real.sqrt ctx.D.inp.t : ℂ) * (pullSt e r).G i j else 0 := fun hT => by
    unfold RichHeatState.liveRow
    exact if_congr (by simp [tabC, hT]) rfl rfl
  unfold RichHeatState.frozenRow frC
  by_cases hx : (e j).1 ∈ ctx.D.extCoords
  · rw [dite_eq_left hx]
    have h1 : (⟨(e j).1, hx⟩ : {x // x ∈ ctx.D.extCoords}) ∈ r.readSet ↔ j ∈ (pullSt e r).read := by
      rw [h0]
      refine ⟨fun h => Finset.mem_image.2 ⟨_, h, rfl⟩, fun h => ?_⟩
      obtain ⟨z, hz, hz'⟩ := Finset.mem_image.1 h
      have : z = ⟨(e j).1, hx⟩ := Subtype.ext hz'
      rwa [← this]
    by_cases hS : j ∈ (pullSt e r).read
    · rw [ite_eq_left hS, ite_eq_left (h1.2 hS)]
      exact (dite_eq_left (c := (e j).1 ∈ ctx.D.extCoords) (t := fun h => r.histH (e i) ⟨(e j).1, h⟩) (e := fun _ => (0 : ℂ)) hx).symm
    · rw [ite_eq_right hS, ite_eq_right fun h => hS (h1.1 h)]; exact hlive fun h => hS (h0.2 h)
  · have hT : (e j).1 ∉ r.T_ext := fun h => hx (T_sub r h)
    rw [dite_eq_right hx, ite_eq_right fun h => hT (h0.1 h)]; exact hlive hT

/-- Second test: `ℓ⁴` norm of the frozen rows. -/
theorem stable_P2 (hc : TCtx l C ctx e a₀ b₀) (h : TC l C fun κ x => pullSt (e κ x) (r κ x)) :
    StableOn l C fun κ x => checkP2 (ctx κ x) (r κ x) := by
  classical
  refine (loc_stable _).cases h.read fun S C1 h1 hS => (loc_stable _).cases (hc.A.mono h1) fun mA C2 h2 hA => ?_
  have s := h2.trans h1
  have hg : ∀ i, Continuous fun p : ℝ × (Matrix n n ℂ × Matrix n n ℂ) =>
      Real.sqrt (Real.sqrt (∑ j, ‖frC mA S p.1 p.2.1 p.2.2 i j‖ ^ 4)) := fun i => by
    refine (continuous_finsetSum _ fun j _ => (continuous_norm.comp ?_).pow 4).sqrt.sqrt
    unfold frC
    split_ifs
    · exact (continuous_snd.comp continuous_snd).matrix_elem i j
    · exact (Complex.continuous_ofReal.comp continuous_fst.sqrt).mul ((continuous_fst.comp continuous_snd).matrix_elem i j)
    · exact continuous_const
  have h3 : ∀ i : n, StableOn l C2 fun κ x => decide (Real.sqrt (Real.sqrt (∑ j, ‖frC mA S (ctx κ x).D.inp.t (pullSt (e κ x) (r κ x)).G
      (pullSt (e κ x) (r κ x)).hist i j‖ ^ 4)) ≤ κ * (2 * (ctx κ x).D.inp.A_bound * (ctx κ x).D.inp.t ^ ((1 + deltaPar) * (1 / 4)))) := fun i =>
    stableOn_le (((hc.t.mono s).prodMk ((h.G.mono s).prodMk (h.hist.mono s))).map_continuous (hg i))
      (((hc.Ab.mono s).map_continuous (continuous_const.mul continuous_id)).map₂ ((hc.pow _).mono s) continuous_mul)
        fun κ hκ q => by
      obtain ⟨c, hc0, hc1⟩ := hc.pow_low ((1 + deltaPar) * (1 / 4)) (s hκ)
      refine not_zero_of_low (mul_pos two_pos hc0) (hc1.mono fun x hx => ?_) q.2
      have := (ctx κ x).D.inp.hA_ge1
      exact mul_le_mul (by linarith) hx hc0.le (by linarith)
  refine (((hc.K.mono s).prodMk (StableOn.pi h3)).map fun p => decide (∀ i, p.1 i = true → p.2 i = true)).congr fun κ hκ => ?_
  filter_upwards [hc.fac κ (s hκ), hS κ (h2 hκ), hA κ hκ] with x q q1 q2
  unfold checkP2
  refine decide_eq_decide.2 ?_
  have h4 : (ctx κ x).H_val ^ ((1 : ℝ) / 4) = (ctx κ x).D.inp.t ^ ((1 + deltaPar) * (1 / 4)) := by
    unfold HeatExecCtx.H_val; rw [← Real.rpow_mul (ctx κ x).D.inp.ht_pos.le]
  have h5 : ∀ i, lpNorm4 ((r κ x).frozenRow (ctx κ x) (e κ x i)) = Real.sqrt (Real.sqrt (∑ j, ‖frC mA S (ctx κ x).D.inp.t
      (pullSt (e κ x) (r κ x)).G (pullSt (e κ x) (r κ x)).hist i j‖ ^ 4)) := fun i => by
    unfold lpNorm4
    rw [← Equiv.sum_comp (e κ x)]
    simp only [frozen_chart, q1, q2]
  rw [q, h4]
  constructor
  · intro g i hi
    obtain ⟨i, rfl⟩ := (e κ x).surjective i
    rw [h5]; exact of_decide_eq_true (g i (decide_eq_true hi))
  · exact fun g i hi => decide_eq_true (by rw [← h5]; exact g (e κ x i) (of_decide_eq_true hi))

/-- Third test: scores. -/
theorem stable_P4 (hc : TCtx l C ctx e a₀ b₀) (h : TC l C fun κ x => pullSt (e κ x) (r κ x))
    (hw : CE C fun κ => ∀ᶠ x in l κ, Wk (r κ x)) {β τ : ℝ → X → ℝ} (hp : ParOK l C β τ) :
    StableOn l C fun κ x => checkP4 (ctx κ x) (r κ x).T_ext (r κ x).yCur (r κ x).G_full (β κ x) ((r κ x).rho0 * τ κ x) := by
  classical
  refine ((StableOn.pi fun i => stableOn_le ((tame_score hc h hw hp).map_continuous (continuous_apply i)) (hc.l_tame 8)
    fun κ hκ h0 => hc.l_low hκ 8 (by norm_num) h0.2).map fun f : n → Bool => decide (∀ i, f i = true)).congr
      fun κ hκ => (hc.fac κ hκ).mono fun x q => ?_
  unfold checkP4
  refine decide_eq_decide.2 ?_
  rw [q]
  simp only [decide_eq_true_eq]
  exact ⟨fun g i => by obtain ⟨i, rfl⟩ := (e κ x).surjective i; exact g i, fun g i => g _⟩

end Tests

/-! ## Choice of a primary -/

lemma continuous_defect : Continuous fun p : (ℝ × ℝ) × (ℂ × ℂ) => heatDefect p.1.1 p.1.2 p.2.1 p.2.2 := by
  unfold heatDefect heatA
  fun_prop

/-- Result of the choice for an optional site. -/
def selO {L : ℕ} [NeZero L] (ctx : HeatExecCtx L) (r : RichHeatState ctx) : Option {x // x ∈ ctx.D.extCoords} → RichHeatState ctx
  | none => r
  | some c => selectPrimaryOrFail ctx r c

omit [Fintype n] [DecidableEq n] in
/-- A site from its chart. -/
lemma of_pe {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} {e : n ≃ {z // z ∈ ctx.D.inp.Q}} {o : Option {x // x ∈ ctx.D.extCoords}} {i : n}
    (h : o.map (pe e) = some i) : ∃ c, o = some c ∧ pe e c = i ∧ c.1 = (e i).1 ∧ extInQ ctx.D c = e i := by
  obtain ⟨c, h1, h2⟩ := Option.map_eq_some_iff.1 h
  exact ⟨c, h1, h2, by rw [← h2, e_pe_val], by rw [← h2, e_pe]⟩

omit [Fintype n] [DecidableEq n] in
/-- **Choice of a primary site.** -/
theorem tc_select [∀ κ, NeBot (l κ)] (hc : TCtx l C ctx e a₀ b₀) (h : TC l C fun κ x => pullSt (e κ x) (r κ x))
    {o : ∀ κ x, Option {z // z ∈ (ctx κ x).D.extCoords}} {i : n} (ho : ∀ κ ∈ C, ∀ᶠ x in l κ, (o κ x).map (pe (e κ x)) = some i) :
    TC l C fun κ x => pullSt (e κ x) (selO (ctx κ x) (r κ x) (o κ x)) := by
  classical
  have ht : StableOn l C fun κ x => decide ((r κ x).primDefectSq + ‖heatDefect ((ctx κ x).D.inp.b_ext (e κ x i).1) (ctx κ x).D.inp.t
      ((ctx κ x).D.inp.r_ext (e κ x i).1) ((pullSt (e κ x) (r κ x)).G i i)‖ ^ 2 ≤
      κ * (ctx κ x).D.inp.t ^ (-1 + (26 / 100 : ℝ) * deltaPar)) := by
    refine stableOn_le (h.pd.map₂ ((((hc.bx i).prodMk hc.t).prodMk ((hc.rx i).prodMk (h.G.map_continuous
      (continuous_id.matrix_elem i i)))).map_continuous ((continuous_norm.comp continuous_defect).pow 2)) continuous_add) (hc.pow _)
        fun κ hκ q => ?_
    obtain ⟨c, h0, h1⟩ := hc.pow_low (-1 + (26 / 100 : ℝ) * deltaPar) hκ
    exact not_zero_of_low h0 h1 q.2
  refine (loc_TC _).cases ht fun b C1 h1 hb => ?_
  have h' := h.mono h1
  cases b
  · have g : TC l C1 fun κ x => { pullSt (e κ x) (r κ x) with status := .numFail, extra := false, piv := none } :=
      { h' with status := stableOn_const _, extra := stableOn_const _, piv := stableOn_const _ }
    refine g.congr fun κ hκ => ?_
    filter_upwards [ho κ (h1 hκ), hb κ hκ, hc.fac κ (h1 hκ)] with x q1 q2 q3
    obtain ⟨c, h2, -, h4, h5⟩ := of_pe q1
    have q2 := of_decide_eq_false q2
    rw [h2]
    unfold selO selectPrimaryOrFail
    dsimp only
    rw [ite_eq_right (by rw [q3, h4, h5]; exact q2)]
    rfl
  · have g : TC l C1 fun κ x => { pullSt (e κ x) (r κ x) with status := .active, extra := false, piv := some i, queue := [] } :=
      { h' with status := stableOn_const _, extra := stableOn_const _, piv := stableOn_const _, queue := stableOn_const _ }
    refine g.congr fun κ hκ => ?_
    filter_upwards [ho κ (h1 hκ), hb κ hκ, hc.fac κ (h1 hκ)] with x q1 q2 q3
    obtain ⟨c, h2, h3, h4, h5⟩ := of_pe q1
    have q2 := of_decide_eq_true q2
    rw [h2]
    unfold selO selectPrimaryOrFail
    dsimp only
    rw [ite_eq_left (by rw [q3, h4, h5]; exact q2)]
    unfold pullSt
    dsimp only
    rw [Option.map_some, h3]
    rfl

/-! ## The levels -/

/-- Slot of an address at a level. -/
def slot {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} (a : Addr ctx) (j : ℕ) : ℕ := if h : j < ctx.J_max then (a.2 ⟨j, h⟩).val else 0

section Levels

variable [∀ κ, NeBot (l κ)]

/-- A child state is tame. -/
theorem tc_child (hc : TCtx l C ctx e a₀ b₀) (h : TC l C fun κ x => pullSt (e κ x) (r κ x)) (hw : CE C fun κ => ∀ᶠ x in l κ, Wk (r κ x))
    (p : ℝ × ℝ) {τ : ℝ → X → ℝ} (ht : TameOn l C τ) (ht0 : CE C fun κ => ∃ a > 0, ∀ᶠ x in l κ, a ≤ τ κ x) :
    TC l C fun κ x => pullSt (e κ x) (advanceChildState (ctx κ x) (r κ x) p (τ κ x)) :=
  { h with
    piv := stableOn_const _
    level := h.level.map (· + 1)
    cell := h.cell.map fun q => (p.1, p.2, q.2.2.1, (p.1 + p.2) / 2)
    G := tame_G (r := fun κ x => advanceChildState (ctx κ x) (r κ x) p (τ κ x)) hc h.y (.const ((p.1 + p.2) / 2))
      (hw.imp fun _ _ q => q.mono fun _ q => q.child p _)
    tau := ht
    beta := .const 0
    tpos := ht0
    bnn := .of_forall fun _ _ => Eventually.of_forall fun _ => le_rfl }

/-- The test of a child is stable. -/
theorem stable_childFail (hc : TCtx l C ctx e a₀ b₀) (h : TC l C fun κ x => pullSt (e κ x) (r κ x))
    (hw : CE C fun κ => ∀ᶠ x in l κ, Wk (r κ x)) (p : ℝ × ℝ) {τ : ℝ → X → ℝ} (ht : TameOn l C τ)
    (ht0 : CE C fun κ => ∃ a > 0, ∀ᶠ x in l κ, a ≤ τ κ x) :
    StableOn l C fun κ x => (checkP1 (ctx κ x) (advanceChildState (ctx κ x) (r κ x) p (τ κ x)).G_full,
      checkP2 (ctx κ x) (advanceChildState (ctx κ x) (r κ x) p (τ κ x)),
      checkP4 (ctx κ x) (r κ x).T_ext (r κ x).yCur (advanceChildState (ctx κ x) (r κ x) p (τ κ x)).G_full 0 ((r κ x).rho0 * τ κ x)) := by
  have g := tc_child hc h hw p ht ht0
  exact (stable_P1 (r := fun κ x => advanceChildState (ctx κ x) (r κ x) p (τ κ x)) hc g.G).prodMk ((stable_P2 hc g).prodMk
    (stable_P4 (r := fun κ x => advanceChildState (ctx κ x) (r κ x) p (τ κ x)) hc g
      (hw.imp fun _ _ q => q.mono fun _ q => q.child p _) (β := fun _ _ => 0)
      ⟨.const 0, ht, .of_forall fun _ _ => Eventually.of_forall fun _ => le_rfl, ht0⟩))

omit [Fintype n] [DecidableEq n] [∀ κ, NeBot (l κ)] in
/-- State after a checkpoint. -/
lemma tc_chk (h : TC l C fun κ x => pullSt (e κ x) (r κ x)) {τ : ℝ → X → ℝ} (ht : TameOn l C τ)
    (ht0 : CE C fun κ => ∃ a > 0, ∀ᶠ x in l κ, a ≤ τ κ x) :
    TC l C fun κ x => { pullSt (e κ x) (r κ x) with beta := 0, tau := τ κ x, piv := none } :=
  { h with
    piv := stableOn_const _
    tau := ht
    beta := .const 0
    tpos := ht0
    bnn := .of_forall fun _ _ => Eventually.of_forall fun _ => le_rfl }

/-- **The recursion over the levels keeps states tame.** -/
theorem tc_advance (f : ℕ) : ∀ {C : Set ℝ}, TCtx l C ctx e a₀ b₀ → ∀ {a : ∀ κ x, Addr (ctx κ x)},
    (∀ j, StableOn l C fun κ x => slot (a κ x) j) → ∀ {r : ∀ κ x, RichHeatState (ctx κ x)}, TC l C (fun κ x => pullSt (e κ x) (r κ x)) →
    (CE C fun κ => ∀ᶠ x in l κ, Wk (r κ x)) → TC l C fun κ x => pullSt (e κ x) (advanceLevels (ctx κ x) (a κ x) f (r κ x)) := by
  classical
  induction f with
  | zero =>
    intro C hc a ha r h hw
    refine (loc_TC _).cases (stable_high hc h hw h.par) fun o C1 h1 ho => ?_
    cases o with
    | some i =>
      refine (tc_select (hc.mono h1) (h.mono h1) ho).congr fun κ hκ => (ho κ hκ).mono fun x q => ?_
      obtain ⟨c, q1, -⟩ := of_pe q
      rw [advance_some (a κ x) 0 (r κ x) q1, show highAt _ _ _ _ = _ from q1]; rfl
    | none =>
      have g : TC l C1 fun κ x => { pullSt (e κ x) (r κ x) with status := .completed, piv := none, exit := none } :=
        { h.mono h1 with status := stableOn_const _, piv := stableOn_const _, exit := .of_eq none fun _ _ => Eventually.of_forall fun _ => rfl }
      refine g.congr fun κ hκ => (ho κ hκ).mono fun x q => ?_
      rw [advance_zero_none (a κ x) (r κ x) (Option.map_eq_none_iff.1 q)]; rfl
  | succ f ih =>
    intro C hc a ha r h hw
    refine (loc_TC _).cases (stable_high hc h hw h.par) fun o C1 h1 ho => ?_
    cases o with
    | some i =>
      refine (tc_select (hc.mono h1) (h.mono h1) ho).congr fun κ hκ => (ho κ hκ).mono fun x q => ?_
      obtain ⟨c, q1, -⟩ := of_pe q
      rw [advance_some (a κ x) _ (r κ x) q1, show highAt _ _ _ _ = _ from q1]; rfl
    | none =>
    refine (loc_TC _).cases (h.level.mono h1) fun m C2 h2 hm => (loc_TC _).cases (hc.J.mono (h2.trans h1)) fun J C3 h3 hJ => ?_
    have s3 := h3.trans (h2.trans h1)
    replace hm := fun κ hκ => hm κ (h3 hκ)
    replace ho := fun κ hκ => ho κ (h2 (h3 hκ))
    by_cases hmJ : m < J
    swap
    · have g : TC l C3 fun κ x => { pullSt (e κ x) (r κ x) with status := .completed, piv := none, exit := none } :=
        { h.mono s3 with status := stableOn_const _, piv := stableOn_const _, exit := .of_eq none fun _ _ => Eventually.of_forall fun _ => rfl }
      refine g.congr fun κ hκ => ?_
      filter_upwards [ho κ hκ, hm κ hκ, hJ κ hκ] with x q q1 q2
      rw [advance_top (a κ x) f (r κ x) (Option.map_eq_none_iff.1 q) (by
        change (r κ x).level = m at q1; rw [q1, q2]; exact hmJ)]; rfl
    replace hc := hc.mono s3
    replace h := h.mono s3
    replace hw := hw.mono s3
    replace ha := fun j => (ha j).mono s3
    obtain ⟨ht, ht0⟩ := sched_ok hc (v := fun κ x => (r κ x).level) h.level
    have hlev : ∀ κ ∈ C3, ∀ᶠ x in l κ, (r κ x).level = m ∧ (r κ x).level < (ctx κ x).J_max := fun κ hκ => by
      filter_upwards [hm κ hκ, hJ κ hκ] with x q1 q2
      change (r κ x).level = m at q1
      exact ⟨q1, by rw [q1, q2]; exact hmJ⟩
    refine (loc_TC _).cases (stable_ridge hc h hw ht ht0) fun o C4 h4 hr => ?_
    cases o with
    | some pi =>
      obtain ⟨p, i⟩ := pi
      -- parameters of the ridge point
      have g : TC l C4 fun κ x => pullSt (e κ x) (ridgeSt (r κ x) (ridgePt (r κ x).beta (r κ x).tau
          (scheduleTau (ctx κ x).D.inp.t ((r κ x).level + 1)) p).1 (ridgePt (r κ x).beta (r κ x).tau
          (scheduleTau (ctx κ x).D.inp.t ((r κ x).level + 1)) p).2) := by
        cases p with
        | inl k => exact
          { h.mono h4 with
            piv := stableOn_const _
            beta := (h.beta.mono h4).map_continuous (continuous_const.mul continuous_id)
            bnn := (h.bnn.mono h4).imp fun κ _ q => q.mono fun x hx => mul_nonneg (by positivity) hx }
        | inr k => exact
          { h.mono h4 with
            piv := stableOn_const _
            beta := .const 0
            tau := (h.tau.mono h4).map₂ (ht.mono h4) (g := fun a b => max ((19 / 20 : ℝ) ^ k * a) b)
              ((continuous_const.mul continuous_fst).max continuous_snd)
            tpos := (ht0.mono h4).imp fun κ _ ⟨a, q0, q1⟩ => ⟨a, q0, q1.mono fun x hx => hx.trans (le_max_right _ _)⟩
            bnn := .of_forall fun _ _ => Eventually.of_forall fun _ => le_rfl }
      have key : ∀ κ ∈ C4, ∀ᶠ x in l κ, ∃ q, ridgePick (ctx κ x) (r κ x) (scheduleTau (ctx κ x).D.inp.t ((r κ x).level + 1)) = some q ∧
          (q.1, q.2.1, pe (e κ x) q.2.2) = ((ridgePt (r κ x).beta (r κ x).tau
          (scheduleTau (ctx κ x).D.inp.t ((r κ x).level + 1)) p).1, (ridgePt (r κ x).beta (r κ x).tau
          (scheduleTau (ctx κ x).D.inp.t ((r κ x).level + 1)) p).2, i) := fun κ hκ => (hr κ hκ).mono fun x q => by
        have q1 := ridge_pullSt (e κ x) (r κ x) (scheduleTau (ctx κ x).D.inp.t ((r κ x).level + 1))
        rw [q] at q1
        exact Option.map_eq_some_iff.1 q1
      refine (tc_select (hc.mono h4) g (o := fun κ x => (ridgePick (ctx κ x) (r κ x)
        (scheduleTau (ctx κ x).D.inp.t ((r κ x).level + 1))).map fun q => q.2.2) (i := i) fun κ hκ => ?_).congr fun κ hκ => ?_
      · filter_upwards [key κ hκ] with x ⟨q, q1, q2⟩
        rw [q1]; exact congrArg some (congrArg (fun z : ℝ × ℝ × n => z.2.2) q2)
      · filter_upwards [key κ hκ, ho κ (h4 hκ), hlev κ (h4 hκ)] with x ⟨q, q1, q2⟩ q3 q4
        rw [advance_ridge (a κ x) f (r κ x) (Option.map_eq_none_iff.1 q3) q4.2 q1, q1]
        have e1 : q.1 = _ := congrArg (fun z : ℝ × ℝ × n => z.1) q2
        have e2 : q.2.1 = _ := congrArg (fun z : ℝ × ℝ × n => z.2.1) q2
        dsimp only at e1 e2
        rw [← e1, ← e2]; rfl
    | none =>
    replace hr : ∀ κ ∈ C4, ∀ᶠ x in l κ, ridgePick (ctx κ x) (r κ x) (scheduleTau (ctx κ x).D.inp.t ((r κ x).level + 1)) = none :=
      fun κ hκ => (hr κ hκ).mono fun x q => by
        have q1 := ridge_pullSt (e κ x) (r κ x) (scheduleTau (ctx κ x).D.inp.t ((r κ x).level + 1))
        rw [q] at q1
        exact Option.map_eq_none_iff.1 q1
    replace hc := hc.mono h4
    replace h := h.mono h4
    replace hw := hw.mono h4
    replace ha := fun j => (ha j).mono h4
    replace ht := ht.mono h4
    replace ht0 := ht0.mono h4
    replace hlev := fun κ hκ => hlev κ (h4 hκ)
    replace ho := fun κ hκ => (ho κ (h4 hκ)).mono fun x q => Option.map_eq_none_iff.1 q
    replace hJ := fun κ hκ => hJ κ (h4 hκ)
    have hk := tc_chk h ht ht0
    by_cases hJ1 : m + 1 = J
    · have g : TC l C4 fun κ x => { pullSt (e κ x) (r κ x) with beta := 0, tau := scheduleTau (ctx κ x).D.inp.t ((r κ x).level + 1), status := .completed, piv := none, exit := none } :=
        { hk with status := stableOn_const _, exit := .of_eq none fun _ _ => Eventually.of_forall fun _ => rfl }
      refine g.congr fun κ hκ => ?_
      filter_upwards [ho κ hκ, hlev κ hκ, hr κ hκ, hJ κ hκ] with x q1 q2 q3 q4
      rw [advance_last (a κ x) f (r κ x) q1 q2.2 q3 (by rw [q2.1, q4]; exact hJ1)]; rfl
    -- the branches
    have hadv : ∀ κ ∈ C4, ∀ᶠ x in l κ, ∃ hl : (r κ x).level < (ctx κ x).J_max, (r κ x).level = m ∧
        advanceLevels (ctx κ x) (a κ x) (f + 1) (r κ x) = branchStep (ctx κ x) (r κ x) ((ctx κ x).childSubdivAt (r κ x).T_ext
          (r κ x).yCur (r κ x).cellLo (r κ x).cellHi ((r κ x).rho0 * scheduleTau (ctx κ x).D.inp.t ((r κ x).level + 1)))
            ((a κ x).2 ⟨(r κ x).level, hl⟩) (advanceLevels (ctx κ x) (a κ x) f) := fun κ hκ => by
      filter_upwards [ho κ hκ, hlev κ hκ, hr κ hκ, hJ κ hκ] with x q1 q2 q3 q4
      exact ⟨q2.2, q2.1, advance_branch (a κ x) f (r κ x) q1 q2.2 q3 (by rw [q2.1, q4]; exact hJ1)⟩
    have htab := fix_child hc h hw (h.rho.map₂ ht continuous_mul) (low_prod h.rpos ht0)
    refine (loc_TC _).cases (ha m) fun s C5 h5 hs => ?_
    have hslot : ∀ κ ∈ C5, ∀ᶠ x in l κ, ∀ hl : (r κ x).level < (ctx κ x).J_max, ((a κ x).2 ⟨(r κ x).level, hl⟩).val = s := fun κ hκ => by
      filter_upwards [hs κ hκ, hlev κ (h5 hκ)] with x q1 q2 hl
      rw [← q1]
      unfold slot
      have : m < (ctx κ x).J_max := by rw [← q2.1]; exact hl
      rw [dite_eq_left this]
      exact congrArg (fun j => ((a κ x).2 j).val) (Fin.ext q2.1)
    by_cases hs0 : s = 0
    · have g : TC l C5 fun κ x => { pullSt (e κ x) (r κ x) with beta := 0, tau := scheduleTau (ctx κ x).D.inp.t ((r κ x).level + 1), status := .completed, piv := none, exit := some (tabN ((ctx κ x).childSubdivAt (r κ x).T_ext (r κ x).yCur (r κ x).cellLo (r κ x).cellHi ((r κ x).rho0 * scheduleTau (ctx κ x).D.inp.t ((r κ x).level + 1)))) } :=
        { hk.mono h5 with status := stableOn_const _, exit := (htab.mono h5).map some }
      refine g.congr fun κ hκ => ?_
      filter_upwards [hadv κ (h5 hκ), hslot κ hκ] with x ⟨hl, _, q2⟩ q3
      rw [q2]
      unfold branchStep
      rw [ite_eq_left ((q3 hl).trans hs0)]; rfl
    refine (loc_TC _).casesF (htab.mono h5) fun T C6 h6 hT => ?_
    have s6 := h6.trans h5
    have hent : ∀ κ ∈ C6, ∀ᶠ x in l κ, ∃ hl : (r κ x).level < (ctx κ x).J_max, ((a κ x).2 ⟨(r κ x).level, hl⟩).val ≠ 0 ∧
        (ctx κ x).childSubdivAt (r κ x).T_ext (r κ x).yCur (r κ x).cellLo (r κ x).cellHi ((r κ x).rho0 * scheduleTau
          (ctx κ x).D.inp.t ((r κ x).level + 1)) ((a κ x).2 ⟨(r κ x).level, hl⟩) = T s := fun κ hκ => by
      filter_upwards [hadv κ (s6 hκ), hslot κ (h6 hκ), hT κ hκ] with x ⟨hl, _, _⟩ q3 q4
      refine ⟨hl, by rw [q3 hl]; exact hs0, ?_⟩
      rw [← q4, ← q3 hl]
      unfold tabN
      rw [dite_eq_left ((a κ x).2 ⟨(r κ x).level, hl⟩).2]; rfl
    -- a branch that is dead
    have hdead : (∀ κ ∈ C6, ∀ᶠ x in l κ, pullSt (e κ x) (advanceLevels (ctx κ x) (a κ x) (f + 1) (r κ x)) =
        { pullSt (e κ x) (r κ x) with beta := 0, tau := scheduleTau (ctx κ x).D.inp.t ((r κ x).level + 1), status := .deadBranch, piv := none }) →
        TC l C6 fun κ x => pullSt (e κ x) (advanceLevels (ctx κ x) (a κ x) (f + 1) (r κ x)) := fun q =>
      TC.congr (c := fun κ x => { pullSt (e κ x) (r κ x) with beta := 0, tau := scheduleTau (ctx κ x).D.inp.t ((r κ x).level + 1), status := .deadBranch, piv := none })
        { hk.mono s6 with status := stableOn_const _ } fun κ hκ => (q κ hκ).mono fun _ q => q.symm
    cases hTs : T s with
    | none =>
      refine hdead fun κ hκ => ?_
      filter_upwards [hadv κ (s6 hκ), hent κ hκ] with x ⟨hl, _, q2⟩ ⟨_, q3, q4⟩
      rw [q2]
      unfold branchStep
      rw [ite_eq_right q3, q4, hTs]; rfl
    | some p =>
    by_cases hp : a₀ < p.2 ∧ p.1 < b₀
    swap
    · refine hdead fun κ hκ => ?_
      filter_upwards [hadv κ (s6 hκ), hent κ hκ, hc.lo κ (s6 hκ), hc.hi κ (s6 hκ)] with x ⟨hl, _, q2⟩ ⟨_, q3, q4⟩ q5 q6
      rw [q2]
      unfold branchStep
      rw [ite_eq_right q3, q4, hTs]
      dsimp only
      rw [ite_eq_right (by rw [q5, q6]; exact hp)]; rfl
    replace hc := hc.mono s6
    replace h := h.mono s6
    replace hw := hw.mono s6
    have hch := tc_child hc h hw p (ht.mono s6) (ht0.mono s6)
    refine (loc_TC _).cases (stable_childFail hc h hw p (ht.mono s6) (ht0.mono s6)) fun v C7 h7 hv => ?_
    have hstep : ∀ κ ∈ C7, ∀ᶠ x in l κ, advanceLevels (ctx κ x) (a κ x) (f + 1) (r κ x) =
        if v.1 = false ∨ v.2.1 = false ∨ v.2.2 = false then
          { advanceChildState (ctx κ x) (r κ x) p (scheduleTau (ctx κ x).D.inp.t ((r κ x).level + 1)) with
            status := .numFail, nextPivot := none }
        else advanceLevels (ctx κ x) (a κ x) f (advanceChildState (ctx κ x) (r κ x) p
          (scheduleTau (ctx κ x).D.inp.t ((r κ x).level + 1))) := fun κ hκ => by
      filter_upwards [hadv κ (s6 (h7 hκ)), hent κ (h7 hκ), hc.lo κ (h7 hκ), hc.hi κ (h7 hκ), hv κ hκ] with x ⟨hl, _, q2⟩ ⟨_, q3, q4⟩ q5 q6 q7
      rw [q2]
      unfold branchStep
      rw [ite_eq_right q3, q4, hTs]
      dsimp only
      rw [ite_eq_left (by rw [q5, q6]; exact hp)]
      refine if_congr ?_ rfl rfl
      unfold advanceChildFail
      rw [← q7]
    by_cases hf : v.1 = false ∨ v.2.1 = false ∨ v.2.2 = false
    · have g : TC l C7 fun κ x => { pullSt (e κ x) (advanceChildState (ctx κ x) (r κ x) p (scheduleTau (ctx κ x).D.inp.t
          ((r κ x).level + 1))) with status := .numFail, piv := none } :=
        { hch.mono h7 with status := stableOn_const _, piv := stableOn_const _ }
      refine g.congr fun κ hκ => (hstep κ hκ).mono fun x q => ?_
      rw [q, ite_eq_left hf]; rfl
    · refine (ih (hc.mono h7) (fun j => ((ha j).mono s6).mono h7) (hch.mono h7) ((hw.mono h7).imp fun _ _ q =>
        q.mono fun _ q => q.child p _)).congr fun κ hκ => (hstep κ hκ).mono fun x q => ?_
      rw [q, ite_eq_right hf]

end Levels

end

end Anderson3D.PrefixLim
