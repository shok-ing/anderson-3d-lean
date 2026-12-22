import Anderson3D.PrefixRuleHeatRun

/-!
# Translation of the heat process: levels, queries, the run, the followed branch

* `advance_sh`, `init_sh`, `mid_sh`, `step_sh`, `run_sh`: each operation commutes with the translation of states.
* `heatAddr_sh`, `heatFinal_sh`, `heatCuts_sh`: the followed address, its final state and the energy cuts.
* `accept_sh`: the test at the end of the branch.
-/

namespace Anderson3D.PrefixRule

open Anderson3D Anderson3D.Operator Anderson3D.StageState Anderson3D.StageTrans Anderson3D.AdaptiveHeat
open Anderson3D.HeatScores Anderson3D.HeatDynamics Anderson3D.HeatExec Anderson3D.ResetGeom Anderson3D.GapBIn
open AndersonTools AndersonTools.Traces AndersonTools.Freedman
open scoped BigOperators Matrix ComplexOrder

noncomputable section

attribute [ext] RichHeatState

lemma choose_some {α : Type*} {o : Option α} {x : α} (hx : o = some x) (h : ∃ x, o = some x) :
    Classical.choose h = x := Option.some.inj ((Classical.choose_spec h).symm.trans hx)

lemma get_some {α : Type*} {o : Option α} {x : α} (hx : o = some x) (h : o.isSome) : o.get h = x := by
  subst hx; rfl

variable {L : ℕ} [NeZero L] (d : Torus3D L) {ctx : HeatExecCtx L}

lemma find_sh (hB : SmallS ctx.D.inp.B) (r : RichHeatState ctx) :
    findHighScorePivot (ctxSh d ctx) (stSh d r) = (findHighScorePivot ctx r).map (eX d ctx) :=
  high_sh d hB r r.beta r.tau

lemma chk_sh (r : RichHeatState ctx) : chkState (ctxSh d ctx) (stSh d r) = stSh d (chkState ctx r) := by
  unfold chkState
  rw [show (ctxSh d ctx).safeScorePhi (stSh d r).T_ext (stSh d r).yCur (stSh d r).G_full 0
    ((stSh d r).rho0 * scheduleTau (ctxSh d ctx).D.inp.t ((stSh d r).level + 1)) = _ from phi_st d r _ _]
  rfl

/-! ### One level, by cases -/

section Cases

variable (a : Addr ctx) (f : ℕ) (r : RichHeatState ctx)

omit d in
lemma advance_some {x : {w // w ∈ ctx.D.extCoords}} (h : findHighScorePivot ctx r = some x) :
    advanceLevels ctx a f r = selectPrimaryOrFail ctx r x := by
  cases f with
  | zero =>
    have h' : ∃ y, findHighScorePivot ctx r = some y := ⟨x, h⟩
    simp only [advanceLevels]; rw [dite_eq_left h', choose_some h h']
  | succ f => simp only [advanceLevels, h]

omit d in
lemma advance_zero_none (h : findHighScorePivot ctx r = none) :
    advanceLevels ctx a 0 r = { r with status := .completed, nextPivot := none, exitExcl := none } := by
  simp only [advanceLevels]; rw [dite_eq_right (by rw [h]; simp)]

omit d in
lemma advance_top (h : findHighScorePivot ctx r = none) (hlev : ¬ r.level < ctx.J_max) :
    advanceLevels ctx a (f + 1) r = { r with status := .completed, nextPivot := none, exitExcl := none } := by
  simp only [advanceLevels, h]; rw [dite_eq_right hlev]

/-- State at a ridge point. -/
def ridgeSt (r : RichHeatState ctx) (b t : ℝ) : RichHeatState ctx :=
  { r with beta := b, tau := t, baseScoreInc := r.cumScoreInc, nextPivot := none,
           phiVal := ctx.safeScorePhi r.T_ext r.yCur r.G_full b (r.rho0 * t) }

omit d in
lemma advance_ridge (h : findHighScorePivot ctx r = none) (hlev : r.level < ctx.J_max)
    {q : ℝ × ℝ × {x // x ∈ ctx.D.extCoords}}
    (hr : ridgePick ctx r (scheduleTau ctx.D.inp.t (r.level + 1)) = some q) :
    advanceLevels ctx a (f + 1) r = selectPrimaryOrFail ctx (ridgeSt r q.1 q.2.1) q.2.2 := by
  have hc : (ridgePick ctx r (scheduleTau ctx.D.inp.t (r.level + 1))).isSome := by rw [hr]; rfl
  simp only [advanceLevels, h]; rw [dite_eq_left hlev, dite_eq_left hc]
  simp only [get_some hr hc]; rfl

omit d in
lemma advance_last (h : findHighScorePivot ctx r = none) (hlev : r.level < ctx.J_max)
    (hr : ridgePick ctx r (scheduleTau ctx.D.inp.t (r.level + 1)) = none) (hJ : r.level + 1 = ctx.J_max) :
    advanceLevels ctx a (f + 1) r = { chkState ctx r with status := .completed, nextPivot := none, exitExcl := none } := by
  have hc : ¬ (ridgePick ctx r (scheduleTau ctx.D.inp.t (r.level + 1))).isSome := by rw [hr]; simp
  simp only [advanceLevels, h]; rw [dite_eq_left hlev, dite_eq_right hc, ite_eq_left hJ]; rfl

omit d in
lemma advance_branch (h : findHighScorePivot ctx r = none) (hlev : r.level < ctx.J_max)
    (hr : ridgePick ctx r (scheduleTau ctx.D.inp.t (r.level + 1)) = none) (hJ : r.level + 1 ≠ ctx.J_max) :
    advanceLevels ctx a (f + 1) r = branchStep ctx r (ctx.childSubdivAt r.T_ext r.yCur r.cellLo r.cellHi
      (r.rho0 * scheduleTau ctx.D.inp.t (r.level + 1))) (a.2 ⟨r.level, hlev⟩) (advanceLevels ctx a f) := by
  have hc : ¬ (ridgePick ctx r (scheduleTau ctx.D.inp.t (r.level + 1))).isSome := by rw [hr]; simp
  simp only [advanceLevels, h]; rw [dite_eq_left hlev, dite_eq_right hc, ite_eq_right hJ]; rfl

end Cases

lemma ridgeSt_sh (r : RichHeatState ctx) (b t : ℝ) : ridgeSt (stSh d r) b t = stSh d (ridgeSt r b t) := by
  unfold ridgeSt
  rw [show (ctxSh d ctx).safeScorePhi (stSh d r).T_ext (stSh d r).yCur (stSh d r).G_full b
    ((stSh d r).rho0 * t) = _ from phi_st d r _ _]
  rfl

lemma branch_sh (r : RichHeatState ctx) (e : Fin ctx.M_child → Option (ℝ × ℝ)) (i : Fin ctx.M_child)
    {k : RichHeatState ctx → RichHeatState ctx} {k' : RichHeatState (ctxSh d ctx) → RichHeatState (ctxSh d ctx)}
    (hk : ∀ s, k' (stSh d s) = stSh d (k s)) :
    branchStep (ctxSh d ctx) (stSh d r) e i k' = stSh d (branchStep ctx r e i k) := by
  classical
  have hs : ∀ p, advanceChildState (ctxSh d ctx) (stSh d r) p
      (scheduleTau (ctxSh d ctx).D.inp.t ((stSh d r).level + 1)) =
      stSh d (advanceChildState ctx r p (scheduleTau ctx.D.inp.t (r.level + 1))) := fun p => child_state_sh d r p _
  unfold branchStep
  rw [chk_sh]
  by_cases h0 : i.val = 0
  · refine (ite_eq_left h0).trans ?_; rw [ite_eq_left h0]; rfl
  · refine (ite_eq_right h0).trans ?_; rw [ite_eq_right h0]
    cases e i with
    | none => rfl
    | some p =>
      dsimp only
      by_cases h1 : ctx.D.E_lo < p.2 ∧ p.1 < ctx.D.E_hi
      · refine (ite_eq_left h1).trans ?_; rw [ite_eq_left h1]
        by_cases h2 : advanceChildFail ctx r p (scheduleTau ctx.D.inp.t (r.level + 1))
        · refine (ite_eq_left ((child_fail_sh d r p _).2 h2)).trans ?_; rw [ite_eq_left h2]
          rw [hs]; rfl
        · refine (ite_eq_right fun h => h2 ((child_fail_sh d r p _).1 h)).trans ?_; rw [ite_eq_right h2]
          rw [hs]; exact hk _
      · refine (ite_eq_right h1).trans ?_; rw [ite_eq_right h1]; rfl

/-- **Levels.** -/
theorem advance_sh (hB : SmallS ctx.D.inp.B) (a : Addr ctx) (f : ℕ) : ∀ r : RichHeatState ctx,
    advanceLevels (ctxSh d ctx) a f (stSh d r) = stSh d (advanceLevels ctx a f r) := by
  classical
  induction f with
  | zero =>
    intro r
    cases hfp : findHighScorePivot ctx r with
    | some x =>
      rw [advance_some a 0 r hfp]
      refine (advance_some (ctx := ctxSh d ctx) a 0 (stSh d r) (x := eX d ctx x) ?_).trans (select_sh d r x)
      rw [find_sh d hB, hfp]; rfl
    | none =>
      rw [advance_zero_none a r hfp]
      refine (advance_zero_none (ctx := ctxSh d ctx) a (stSh d r) ?_).trans rfl
      rw [find_sh d hB, hfp]; rfl
  | succ f ih =>
    intro r
    cases hfp : findHighScorePivot ctx r with
    | some x =>
      rw [advance_some a _ r hfp]
      refine (advance_some (ctx := ctxSh d ctx) a _ (stSh d r) (x := eX d ctx x) ?_).trans (select_sh d r x)
      rw [find_sh d hB, hfp]; rfl
    | none =>
      have hfp' : findHighScorePivot (ctxSh d ctx) (stSh d r) = none := by rw [find_sh d hB, hfp]; rfl
      by_cases hlev : r.level < ctx.J_max
      · have hrs := ridge_sh d hB r (scheduleTau ctx.D.inp.t (r.level + 1))
        cases hr : ridgePick ctx r (scheduleTau ctx.D.inp.t (r.level + 1)) with
        | some q =>
          rw [hr] at hrs
          rw [advance_ridge a f r hfp hlev hr]
          refine (advance_ridge (ctx := ctxSh d ctx) a f (stSh d r) hfp' hlev hrs).trans ?_
          rw [ridgeSt_sh]; exact select_sh d _ _
        | none =>
          rw [hr] at hrs
          by_cases hJ : r.level + 1 = ctx.J_max
          · rw [advance_last a f r hfp hlev hr hJ]
            refine (advance_last (ctx := ctxSh d ctx) a f (stSh d r) hfp' hlev hrs hJ).trans ?_
            rw [chk_sh]; rfl
          · rw [advance_branch a f r hfp hlev hr hJ]
            refine (advance_branch (ctx := ctxSh d ctx) a f (stSh d r) hfp' hlev hrs hJ).trans ?_
            rw [T_sh, show (ctxSh d ctx).childSubdivAt (sh d r.T_ext) (stSh d r).yCur (stSh d r).cellLo (stSh d r).cellHi
              ((stSh d r).rho0 * scheduleTau (ctxSh d ctx).D.inp.t ((stSh d r).level + 1)) = _ from
              child_sh d ctx _ _ _ _ _]
            exact branch_sh d r _ _ ih
      · rw [advance_top a f r hfp hlev]
        exact advance_top (ctx := ctxSh d ctx) a f (stSh d r) hfp' hlev

/-! ## Start -/

lemma dead_sh (hB : SmallS ctx.D.inp.B) : deadRichState (ctxSh d ctx) = stSh d (deadRichState ctx) := by
  have h : SiteOrd.firstSite (ctxSh d ctx).D.inp.B = SiteOrd.firstSite ctx.D.inp.B + d :=
    firstSite_sh d ctx.D.inp.hB_ne hB
  unfold deadRichState
  rw [h]; rfl

theorem init_sh (hB : SmallS ctx.D.inp.B) (a : Addr ctx) :
    richInit (ctxSh d ctx) a = stSh d (richInit ctx a) := by
  classical
  have h : SiteOrd.firstSite (ctxSh d ctx).D.inp.B = SiteOrd.firstSite ctx.D.inp.B + d :=
    firstSite_sh d ctx.D.inp.hB_ne hB
  unfold richInit
  rw [show (ctxSh d ctx).initCells a.1 = ctx.initCells a.1 from congrFun (initCells_sh d ctx) a.1]
  cases hc : ctx.initCells a.1 with
  | none => exact dead_sh d hB
  | some c =>
    dsimp only
    by_cases h1 : ctx.D.E_lo < c.2.1 ∧ c.1 < ctx.D.E_hi
    · rw [ite_eq_left h1]
      refine (ite_eq_left h1).trans ?_
      rw [← advance_sh d hB, h]
      have hG : (cutSchrodingerMat L (ctxSh d ctx).D.inp.Q (ctxSh d ctx).D.inp.y0 ((c.1 + c.2.1) / 2))⁻¹ =
          shG d (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 ((c.1 + c.2.1) / 2))⁻¹ := cutInv_sh d _ _ _
      have hphi : (ctxSh d ctx).safeScorePhi ∅ (ctxSh d ctx).D.inp.y0
          (shG d (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 ((c.1 + c.2.1) / 2))⁻¹)
          ((ctxSh d ctx).D.inp.t ^ (-10 : ℝ)) c.2.2 = ctx.safeScorePhi ∅ ctx.D.inp.y0
          (cutSchrodingerMat L ctx.D.inp.Q ctx.D.inp.y0 ((c.1 + c.2.1) / 2))⁻¹ (ctx.D.inp.t ^ (-10 : ℝ)) c.2.2 :=
        safePhi_sh d ctx ∅ _ _ _ _
      rw [hG, hphi]
      rfl
    · rw [ite_eq_right h1]
      exact (ite_eq_right h1).trans (dead_sh d hB)

/-! ## One query -/

lemma updG_sh {Q : Finset (Torus3D L)} (G : Matrix {x // x ∈ Q} {x // x ∈ Q} ℂ) (x : {x // x ∈ Q}) (ξ : ℂ) :
    heatUpdatedG (shG d G) (eqv d Q x) ξ = shG d (heatUpdatedG G x ξ) :=
  shG_ext d fun i j => by
    unfold heatUpdatedG
    rw [Matrix.of_apply, Matrix.of_apply, shG_eqv, shG_eqv, shG_eqv, shG_eqv]

lemma update_sh (y : Torus3D L → ℂ) (x : Torus3D L) (v : ℂ) :
    Function.update (shf d y) (x + d) v = shf d (Function.update y x v) :=
  shf_eq d fun z => by
    rw [Function.update_apply, Function.update_apply, shf_add]
    exact if_congr (add_left_inj d) rfl rfl

/-! ### The state after a query, field by field -/

section Fields

variable (r : RichHeatState ctx) (c : {x // x ∈ ctx.D.extCoords}) (s : Bool)

/-- Update coefficient. -/
def midXi (ctx : HeatExecCtx L) (c : {x // x ∈ ctx.D.extCoords}) (s : Bool) : ℂ :=
  heatXi ctx.D.inp.t (heatDelta (ctx.D.inp.b_ext c.1) ctx.D.inp.lam ctx.D.inp.t_f s) (ctx.D.inp.r_ext c.1)

/-- A late reversal. -/
abbrev LateRev (ctx : HeatExecCtx L) (c : {x // x ∈ ctx.D.extCoords}) (s : Bool) : Prop :=
  ctx.D.inp.t ^ aPar < ctx.D.inp.lam ∧ heatIsReversal (ctx.D.inp.b_ext c.1) s = true

/-- Depth of the first entry. -/
def headK {α : Type*} : List (α × ℕ) → ℕ
  | [] => 0
  | (_, k) :: _ => k

/-- Sites added to the queue. -/
def nearQ (ctx : HeatExecCtx L) (S : Finset {x // x ∈ ctx.D.extCoords}) (c : {x // x ∈ ctx.D.extCoords}) :
    List {x // x ∈ ctx.D.extCoords} :=
  open Classical in
  ctx.extCoordList.filter fun w => decide (w ∉ S ∧ (torusL1Dist L w.1 c.1 : ℝ) ≤ (Nat.ceil (ctx.D.inp.t ^ (-uPar)) : ℝ))

omit d in
lemma mid_y : (richStepMid ctx r c s).yCur = Function.update r.yCur c.1
    ((if s then heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f else -heatTargetMag ctx.D.inp.lam ctx.D.inp.t_f : ℝ) : ℂ) := rfl

omit d in
lemma mid_G : (richStepMid ctx r c s).G_full = heatUpdatedG r.G_full (extInQ ctx.D c) (midXi ctx c s) := rfl

omit d in
open Classical in
lemma mid_read : (richStepMid ctx r c s).readSet = insert c r.readSet := rfl

omit d in
open Classical in
lemma mid_queue : (richStepMid ctx r c s).queue = (if r.isExtra then r.queue.tail else r.queue) ++
    (if LateRev ctx c s then (nearQ ctx (insert c r.readSet) c).map
      fun w => (w, (if r.isExtra then headK r.queue else 0) + 1) else []) := by
  have h : headK r.queue = (match r.queue with | [] => 0 | (_, d) :: _ => d) := by cases r.queue <;> rfl
  rw [h]
  rfl

omit d in
open Classical in
lemma mid_revs : (richStepMid ctx r c s).blockRevs = if LateRev ctx c s then insert c r.blockRevs else r.blockRevs := rfl

omit d in
open Classical in
lemma mid_centers : (richStepMid ctx r c s).revCenters =
    if heatIsReversal (ctx.D.inp.b_ext c.1) s then insert c r.revCenters else r.revCenters := rfl

omit d in
lemma mid_erc : (richStepMid ctx r c s).extraRevCount =
    if r.isExtra ∧ heatIsReversal (ctx.D.inp.b_ext c.1) s then r.extraRevCount + 1 else r.extraRevCount := rfl

omit d in
lemma mid_def : (richStepMid ctx r c s).primDefectSq = if r.isExtra then r.primDefectSq else r.primDefectSq +
    ‖heatDefect (ctx.D.inp.b_ext c.1) ctx.D.inp.t (ctx.D.inp.r_ext c.1) (r.G_full (extInQ ctx.D c) (extInQ ctx.D c))‖ ^ 2 :=
  rfl

omit d in
open Classical in
lemma mid_hist (i : {w // w ∈ ctx.D.inp.Q}) (x : {x // x ∈ ctx.D.extCoords}) :
    (richStepMid ctx r c s).histH i x = if x = c then r.liveRow ctx i (extInQ ctx.D c) else r.histH i x := rfl

omit d in
open Classical in
lemma mid_cum (i : {w // w ∈ ctx.D.inp.Q}) : (richStepMid ctx r c s).cumScoreInc i =
    if i.1 ∈ ctx.D.inp.A0 \ (ctx.D.inp.B ∪ (richStepMid ctx r c s).T_ext) then r.cumScoreInc i +
      (ctx.safeRowScore (richStepMid ctx r c s).T_ext (richStepMid ctx r c s).yCur (richStepMid ctx r c s).G_full
        r.beta (r.rho0 * r.tau) i - ctx.safeRowScore r.T_ext r.yCur r.G_full r.beta (r.rho0 * r.tau) i) / ctx.l
    else r.cumScoreInc i := rfl

omit d in
lemma mid_phi : (richStepMid ctx r c s).phiVal = ctx.safeScorePhi (richStepMid ctx r c s).T_ext
    (richStepMid ctx r c s).yCur (richStepMid ctx r c s).G_full r.beta (r.rho0 * r.tau) := rfl

end Fields

section Mid

variable (r : RichHeatState ctx) (c : {x // x ∈ ctx.D.extCoords}) (s : Bool)

lemma b_ext_sh : (ctxSh d ctx).D.inp.b_ext (eX d ctx c).1 = ctx.D.inp.b_ext c.1 := shf_add d _ c.1

lemma r_ext_sh : (ctxSh d ctx).D.inp.r_ext (eX d ctx c).1 = ctx.D.inp.r_ext c.1 := shf_add d _ c.1

lemma late_sh : LateRev (ctxSh d ctx) (eX d ctx c) s ↔ LateRev ctx c s := by
  unfold LateRev; rw [b_ext_sh]; exact Iff.rfl

lemma insert_sh [DecidableEq {x // x ∈ ctx.D.extCoords}] [DecidableEq {x // x ∈ (ctxSh d ctx).D.extCoords}]
    (S : Finset {x // x ∈ ctx.D.extCoords}) : insert (eX d ctx c) (mX d S) = mX d (insert c S) := by
  ext x
  obtain ⟨x, rfl⟩ := (eX d ctx).surjective x
  rw [Finset.mem_insert, mem_mX, mem_mX, Finset.mem_insert, (eX d ctx).injective.eq_iff]

lemma nearQ_sh (hB : SmallS ctx.D.inp.B) (S : Finset {x // x ∈ ctx.D.extCoords}) :
    nearQ (ctxSh d ctx) (mX d S) (eX d ctx c) = (nearQ ctx S c).map (eX d ctx) := by
  classical
  unfold nearQ
  rw [extList_sh d ctx hB, List.filter_map]
  refine congrArg (List.map _) (congrArg (fun p => List.filter p ctx.extCoordList) (funext fun x => decide_eq_decide.2 ?_))
  refine and_congr (not_congr (mem_mX d)) ?_
  rw [eX_val, eX_val, l1_shift]; exact Iff.rfl

lemma midRead_sh : (richStepMid (ctxSh d ctx) (stSh d r) (eX d ctx c) s).readSet = mX d (richStepMid ctx r c s).readSet := by
  rw [mid_read, mid_read]; exact insert_sh d c _

lemma midT_sh : (richStepMid (ctxSh d ctx) (stSh d r) (eX d ctx c) s).T_ext = sh d (richStepMid ctx r c s).T_ext := by
  unfold RichHeatState.T_ext; rw [midRead_sh]; exact image_sh d ctx _

lemma midY_sh : (richStepMid (ctxSh d ctx) (stSh d r) (eX d ctx c) s).yCur = shf d (richStepMid ctx r c s).yCur :=
  update_sh d r.yCur c.1 _

lemma midG_sh : (richStepMid (ctxSh d ctx) (stSh d r) (eX d ctx c) s).G_full = shG d (richStepMid ctx r c s).G_full := by
  rw [mid_G, mid_G]
  have h : midXi (ctxSh d ctx) (eX d ctx c) s = midXi ctx c s := by
    unfold midXi; rw [b_ext_sh, r_ext_sh]; rfl
  rw [h]; exact updG_sh d r.G_full (extInQ ctx.D c) _

lemma midQ_sh (hB : SmallS ctx.D.inp.B) : (richStepMid (ctxSh d ctx) (stSh d r) (eX d ctx c) s).queue =
    (richStepMid ctx r c s).queue.map (Prod.map (eX d ctx) id) := by
  classical
  rw [mid_queue, mid_queue, List.map_append]
  have h1 : headK (stSh d r).queue = headK r.queue := by
    change headK (r.queue.map (Prod.map (eX d ctx) id)) = _
    cases r.queue <;> rfl
  have h2 : (stSh d r).isExtra = r.isExtra := rfl
  have h3 : (stSh d r).queue = r.queue.map (Prod.map (eX d ctx) id) := rfl
  have h4 : insert (eX d ctx c) (stSh d r).readSet = mX d (insert c r.readSet) := insert_sh d c _
  rw [h1, h2, h3, h4, nearQ_sh d c hB]
  congr 1
  · split_ifs
    · rw [List.map_tail]
    · rfl
  · by_cases h : LateRev ctx c s
    · rw [ite_eq_left h, ite_eq_left ((late_sh d c s).2 h), List.map_map, List.map_map]; rfl
    · rw [ite_eq_right h, ite_eq_right fun h' => h ((late_sh d c s).1 h')]; rfl

theorem mid_sh (hB : SmallS ctx.D.inp.B) :
    richStepMid (ctxSh d ctx) (stSh d r) (eX d ctx c) s = stSh d (richStepMid ctx r c s) := by
  classical
  refine RichHeatState.ext rfl (midRead_sh d r c s) (midY_sh d r c s) rfl rfl rfl rfl rfl rfl rfl rfl rfl (midG_sh d r c s) rfl rfl
    (midQ_sh d r c s hB) rfl ?_ ?_ rfl ?_ rfl ?_ ?_ ?_ rfl ?_ rfl
  · rw [mid_revs]
    change _ = mX d (richStepMid ctx r c s).blockRevs
    rw [mid_revs]
    by_cases h : LateRev ctx c s
    · rw [ite_eq_left h, ite_eq_left ((late_sh d c s).2 h)]; exact insert_sh d c _
    · rw [ite_eq_right h, ite_eq_right fun h' => h ((late_sh d c s).1 h')]; rfl
  · rw [mid_centers]
    change _ = mX d (richStepMid ctx r c s).revCenters
    rw [mid_centers, b_ext_sh]
    split_ifs
    · exact insert_sh d c _
    · rfl
  · rw [mid_erc]
    change _ = (richStepMid ctx r c s).extraRevCount
    rw [mid_erc, b_ext_sh]; rfl
  · rw [mid_def]
    change _ = (richStepMid ctx r c s).primDefectSq
    rw [mid_def, b_ext_sh, r_ext_sh, extInQ_sh]
    rw [show (stSh d r).G_full (eQ d ctx (extInQ ctx.D c)) (eQ d ctx (extInQ ctx.D c)) = _ from shG_eqv d r.G_full _ _]
    rfl
  · funext i x
    obtain ⟨i, rfl⟩ := (eQ d ctx).surjective i
    obtain ⟨x, rfl⟩ := (eX d ctx).surjective x
    rw [mid_hist]
    change _ = (richStepMid ctx r c s).histH ((eQ d ctx).symm (eQ d ctx i)) ((eX d ctx).symm (eX d ctx x))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, mid_hist, extInQ_sh, live_sh]
    refine if_congr (eX d ctx).injective.eq_iff rfl ?_
    change r.histH ((eQ d ctx).symm (eQ d ctx i)) ((eX d ctx).symm (eX d ctx x)) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · funext i
    obtain ⟨i, rfl⟩ := (eQ d ctx).surjective i
    have hc : (stSh d r).cumScoreInc (eQ d ctx i) = r.cumScoreInc i := by
      change r.cumScoreInc ((eQ d ctx).symm (eQ d ctx i)) = _
      rw [Equiv.symm_apply_apply]
    rw [mid_cum]
    change _ = (richStepMid ctx r c s).cumScoreInc ((eQ d ctx).symm (eQ d ctx i))
    rw [Equiv.symm_apply_apply, mid_cum, midT_sh, midY_sh, midG_sh, safeRow_sh, score_st, hc, surv_sh]
    exact if_congr (mem_sh d) rfl rfl
  · rw [mid_phi]
    change _ = (richStepMid ctx r c s).phiVal
    rw [mid_phi, midT_sh, midY_sh, midG_sh]; exact safePhi_sh d ctx _ _ _ _ _

/-! ### Stop tests and the whole step -/

lemma spatial_sh : (projBranchState (ctxSh d ctx) (stSh d r)).spatialStopTriggered (eX d ctx c) s =
    (projBranchState ctx r).spatialStopTriggered c s := by
  classical
  unfold HeatBranchState.spatialStopTriggered
  refine decide_eq_decide.2 (and_congr Iff.rfl ((sh_sh d ctx.D.inp.Q).exists_iff fun z => ?_))
  have h1 : (if heatIsReversal ((ctxSh d ctx).D.inp.b_ext (eX d ctx c).1) s then
      insert (eX d ctx c) (projBranchState (ctxSh d ctx) (stSh d r)).revCenters
      else (projBranchState (ctxSh d ctx) (stSh d r)).revCenters) =
      mX d (if heatIsReversal (ctx.D.inp.b_ext c.1) s then insert c (projBranchState ctx r).revCenters
        else (projBranchState ctx r).revCenters) := by
    rw [b_ext_sh]
    split_ifs
    · exact insert_sh d c _
    · rfl
  rw [h1, Finset.filter_map, Finset.card_map]
  refine iff_of_eq (congrArg (fun S : Finset _ => ctx.D.inp.B0 < S.card) (Finset.filter_congr fun w _ => ?_))
  change (torusL1Dist L (w.1 + d) (z + d) : ℝ) ≤ _ ↔ _
  rw [l1_shift]; exact Iff.rfl

lemma fail_sh : richStepNumFailCond (ctxSh d ctx) (stSh d r) ↔ richStepNumFailCond ctx r := by
  unfold richStepNumFailCond
  rw [p2_sh, T_sh, show checkP1 (ctxSh d ctx) (stSh d r).G_full = _ from p1_sh d r.G_full,
    show checkP4 (ctxSh d ctx) (sh d r.T_ext) (stSh d r).yCur (stSh d r).G_full (stSh d r).beta
      ((stSh d r).rho0 * (stSh d r).tau) = _ from p4_sh d _ _ _ _ _,
    show (stSh d r).revCenters.card = r.revCenters.card from Finset.card_map _,
    show (stSh d r).readSet.card = r.readSet.card from Finset.card_map _]
  exact Iff.rfl

theorem step_sh (hB : SmallS ctx.D.inp.B) (a : Addr ctx) :
    richStepWith (ctxSh d ctx) a (stSh d r) (eX d ctx c) s = stSh d (richStepWith ctx a r c s) := by
  classical
  unfold richStepWith
  dsimp only
  rw [spatial_sh, mid_sh d r c s hB]
  by_cases h1 : (projBranchState ctx r).spatialStopTriggered c s = true
  · refine (ite_eq_left h1).trans ?_; rw [ite_eq_left h1]; rfl
  · refine (ite_eq_right h1).trans ?_; rw [ite_eq_right h1]
    by_cases h2 : richStepNumFailCond ctx (richStepMid ctx r c s)
    · refine (ite_eq_left ((fail_sh d _).2 h2)).trans ?_; rw [ite_eq_left h2]; rfl
    · refine (ite_eq_right fun h => h2 ((fail_sh d _).1 h)).trans ?_; rw [ite_eq_right h2]
      have hq := pop_sh d (richStepMid ctx r c s).readSet (richStepMid ctx r c s).queue
      rw [show popUnreadQueue (ctxSh d ctx) (stSh d (richStepMid ctx r c s)).readSet (stSh d (richStepMid ctx r c s)).queue =
        _ from hq]
      cases popUnreadQueue ctx (richStepMid ctx r c s).readSet (richStepMid ctx r c s).queue with
      | some q => rfl
      | none =>
        exact advance_sh d hB a (ctx.J_max - (richStepMid ctx r c s).level)
          { richStepMid ctx r c s with status := .active, queue := [], blockRevs := ∅ }

end Mid

/-! ## The run -/

/-- **The run of the translated context.** -/
theorem run_sh (hB : SmallS ctx.D.inp.B) (a : Addr ctx) {ω : Replies ctx} {ω' : Replies (ctxSh d ctx)}
    (hω : ∀ x, ω' (eX d ctx x) = ω x) (k : ℕ) :
    richRun (ctxSh d ctx) a k ω' = stSh d (richRun ctx a k ω) := by
  classical
  induction k with
  | zero => exact init_sh d hB a
  | succ k ih =>
    rcases run_succ (ctx := ctx) a k ω with ⟨h1, c, h2, h3⟩ | ⟨h1, h2⟩
    · rcases run_succ (ctx := ctxSh d ctx) a k ω' with ⟨_, c', h2', h3'⟩ | ⟨h1', _⟩
      · rw [ih] at h2' h3'
        have h4 : (stSh d (richRun ctx a k ω)).nextPivot = some (eX d ctx c) := by
          change (richRun ctx a k ω).nextPivot.map _ = _; rw [h2]; rfl
        obtain rfl : eX d ctx c = c' := Option.some.inj (h4.symm.trans h2')
        rw [h3', h3, hω, step_sh d _ _ _ hB]
      · rw [ih] at h1'
        rcases h1' with h | h
        · exact absurd h1 h
        · change (richRun ctx a k ω).nextPivot.map _ = _ at h
          rw [h2] at h; cases h
    · rcases run_succ (ctx := ctxSh d ctx) a k ω' with ⟨h1', c', h2', _⟩ | ⟨_, h2'⟩
      · rw [ih] at h1' h2'
        rcases h1 with h | h
        · exact absurd h1' h
        · change (richRun ctx a k ω).nextPivot.map _ = _ at h2'
          rw [h] at h2'; cases h2'
      · rw [h2', h2, ih]

end

end Anderson3D.PrefixRule
