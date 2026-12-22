import Anderson3D.PrefixRuleHeat

/-!
# Translation of the heat process

`stSh d r` is the translate of a state of one branch.  Every operation of the process commutes with it:
scores, tests, tables of cells, order of the sites, ridge, queries.

* `run_sh`: the run of the translated context with the translated replies is the translated run.

`SmallB ctx`: the core is small against the side of the torus; then its anchor moves with it.
-/

namespace Anderson3D.PrefixRule

open Anderson3D Anderson3D.Operator Anderson3D.StageState Anderson3D.StageTrans Anderson3D.AdaptiveHeat
open Anderson3D.HeatScores Anderson3D.HeatDynamics Anderson3D.HeatExec Anderson3D.ResetGeom Anderson3D.GapBIn
open AndersonTools AndersonTools.Traces AndersonTools.Freedman
open scoped BigOperators Matrix ComplexOrder

noncomputable section

/-! ## Order of the sites -/

section Order

set_option linter.unusedSectionVars false

lemma toList_perm {α β : Type*} (e : α ↪ β) (S : Finset α) : (S.map e).toList.Perm (S.toList.map e) := by
  refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (S.nodup_toList.map e.injective)).2 fun x => ?_
  rw [Finset.mem_toList, Finset.mem_map, List.mem_map]
  exact exists_congr fun a => and_congr Finset.mem_toList.symm Iff.rfl

variable {L : ℕ} [NeZero L] (d : Torus3D L)

lemma key_shift (a x : Torus3D L) : SiteOrd.key (a + d) (x + d) = SiteOrd.key a x := by
  unfold SiteOrd.key; rw [add_sub_add_right_eq_sub]

lemma sortBy_map {α β κ : Type*} [LinearOrder κ] (e : α → β) {f : α → κ} {f' : β → κ} (h : ∀ x, f' (e x) = f x)
    (l : List α) : SiteOrd.sortBy f' (l.map e) = (SiteOrd.sortBy f l).map e := by
  unfold SiteOrd.sortBy
  refine (List.map_mergeSort fun a _ b _ => ?_).symm
  rw [h, h]

/-- Diameter below a third of the side. -/
def SmallS (B : Finset (Torus3D L)) : Prop := ∀ u ∈ B, ∀ v ∈ B, 3 * torusL1Dist L u v < L

lemma anchor_sh {B : Finset (Torus3D L)} (hB : B.Nonempty) (h : SmallS B) :
    unwrappedAnchor (sh d B) = unwrappedAnchor B + d := by
  have h1 : sh d B = B.image (· + d) := by
    unfold sh; rw [Finset.map_eq_image]; rfl
  rw [h1, unwrappedAnchor_translate B d hB h]

lemma siteOrder_sh {B : Finset (Torus3D L)} (hB : B.Nonempty) (h : SmallS B) :
    SiteOrd.siteOrder (sh d B) = (SiteOrd.siteOrder B).map (· + d) := by
  unfold SiteOrd.siteOrder
  rw [anchor_sh d hB h, ← sortBy_map (· + d) (key_shift d (unwrappedAnchor B))]
  refine SiteOrd.sortBy_congr (SiteOrd.key_injective _) ?_
  exact toList_perm _ _

lemma firstSite_sh {B : Finset (Torus3D L)} (hB : B.Nonempty) (h : SmallS B) :
    SiteOrd.firstSite (sh d B) = SiteOrd.firstSite B + d := by
  have h1 := SiteOrd.firstSite_mem hB
  unfold SiteOrd.firstSite at h1 ⊢
  rw [siteOrder_sh d hB h]
  cases h2 : SiteOrd.siteOrder B with
  | nil =>
    have h3 := SiteOrd.length_siteOrder B
    rw [h2] at h3
    exact absurd (Finset.card_eq_zero.1 h3.symm) hB.ne_empty
  | cons a l => rfl

end Order

/-! ## Sites, scores and tables of one context -/

section Ctx

variable {L : ℕ} [NeZero L] (d : Torus3D L) (ctx : HeatExecCtx L)

/-- Bijection of the exterior sites. -/
def eX : {x // x ∈ ctx.D.extCoords} ≃ {x // x ∈ (ctxSh d ctx).D.extCoords} :=
  Sh.equiv (d := d) fun x => by
    rw [show (ctxSh d ctx).D.extCoords = sh d ctx.D.extCoords from ext_sh d ctx.D]; exact mem_sh d

lemma eX_val (x : {x // x ∈ ctx.D.extCoords}) : (eX d ctx x).1 = x.1 + d := rfl

/-- Bijection of the box. -/
abbrev eQ : {x // x ∈ ctx.D.inp.Q} ≃ {x // x ∈ (ctxSh d ctx).D.inp.Q} := eqv d ctx.D.inp.Q

lemma extInQ_sh (x : {x // x ∈ ctx.D.extCoords}) :
    extInQ (ctxSh d ctx).D (eX d ctx x) = eQ d ctx (extInQ ctx.D x) := rfl

lemma image_sh (S : Finset {x // x ∈ ctx.D.extCoords}) :
    (S.map (eX d ctx).toEmbedding).image Subtype.val = sh d (S.image Subtype.val) := by
  refine sh_eq d fun x => ?_
  simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
    exact ⟨z, hz, add_right_cancel h⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩

lemma surv_sh (T : Finset (Torus3D L)) : (ctxSh d ctx).D.inp.A0 \ ((ctxSh d ctx).D.inp.B ∪ sh d T) =
    sh d (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T)) := by rw [sh_sdiff, sh_union]; rfl

lemma act_sh (T : Finset (Torus3D L)) : (ctxSh d ctx).D.inp.A0 \ sh d T = sh d (ctx.D.inp.A0 \ T) := by
  rw [sh_sdiff]; rfl

lemma mem_qf (Q S : Finset (Torus3D L)) (i : {x // x ∈ Q}) :
    eqv d Q i ∈ qFilter (sh d Q) (sh d S) ↔ i ∈ qFilter Q S := by
  unfold qFilter
  rw [Finset.mem_filter, Finset.mem_filter, eqv_val, mem_sh]
  exact and_congr (iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) Iff.rfl

/-- **Scores.** -/
lemma safeRow_sh (T : Finset (Torus3D L)) (y : Torus3D L → ℂ) (G : Matrix {w // w ∈ ctx.D.inp.Q} {w // w ∈ ctx.D.inp.Q} ℂ)
    (β α : ℝ) (i : {w // w ∈ ctx.D.inp.Q}) :
    (ctxSh d ctx).safeRowScore (sh d T) (shf d y) (shG d G) β α (eQ d ctx i) = ctx.safeRowScore T y G β α i := by
  classical
  unfold HeatExecCtx.safeRowScore
  dsimp only
  rw [surv_sh]
  by_cases hM : (regMat (cutBoxX ctx.D.inp.Q y (qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T)))
      (qFilter ctx.D.inp.Q ctx.D.inp.B) G)
      (weightedGreenCol (cutBoxD ctx.D.inp.Q y) (qFilter ctx.D.inp.Q ctx.D.inp.B) G) β α).PosDef
  · have hM' := (reg_sh d ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T)) ctx.D.inp.B y G β α).2 hM
    rw [dite_eq_left hM]
    refine (dite_eq_left hM').trans ?_
    by_cases hi : i ∈ qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T))
    · rw [dite_eq_left hi]
      refine (dite_eq_left ((mem_qf d _ _ i).2 hi)).trans ?_
      exact score_sh d _ _ _ y G β α hM' hM ⟨i, hi⟩
    · rw [dite_eq_right hi]
      exact dite_eq_right fun h => hi ((mem_qf d _ _ i).1 h)
  · rw [dite_eq_right hM]
    exact dite_eq_right fun h => hM ((reg_sh d _ _ _ y G β α).1 h)

lemma safePhi_sh (T : Finset (Torus3D L)) (y : Torus3D L → ℂ) (G : Matrix {w // w ∈ ctx.D.inp.Q} {w // w ∈ ctx.D.inp.Q} ℂ)
    (β α : ℝ) :
    (ctxSh d ctx).safeScorePhi (sh d T) (shf d y) (shG d G) β α = ctx.safeScorePhi T y G β α := by
  classical
  unfold HeatExecCtx.safeScorePhi
  dsimp only
  rw [surv_sh]
  by_cases hM : (regMat (cutBoxX ctx.D.inp.Q y (qFilter ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T)))
      (qFilter ctx.D.inp.Q ctx.D.inp.B) G)
      (weightedGreenCol (cutBoxD ctx.D.inp.Q y) (qFilter ctx.D.inp.Q ctx.D.inp.B) G) β α).PosDef
  · have hM' := (reg_sh d ctx.D.inp.Q (ctx.D.inp.A0 \ (ctx.D.inp.B ∪ T)) ctx.D.inp.B y G β α).2 hM
    rw [dite_eq_left hM]
    exact (dite_eq_left hM').trans (phi_sh d _ _ _ y G β α ctx.l hM' hM)
  · rw [dite_eq_right hM]
    exact dite_eq_right fun h => hM ((reg_sh d _ _ _ y G β α).1 h)

lemma opInv_sh (y : Torus3D L → ℂ) (E C : ℝ) :
    OpNormLe (cutSchrodingerMat L (ctxSh d ctx).D.inp.Q (shf d y) E)⁻¹ C ↔
      OpNormLe (cutSchrodingerMat L ctx.D.inp.Q y E)⁻¹ C := by
  rw [show (cutSchrodingerMat L (ctxSh d ctx).D.inp.Q (shf d y) E)⁻¹ = shG d (cutSchrodingerMat L ctx.D.inp.Q y E)⁻¹ from
    cutInv_sh d _ y E]
  exact opNormLe_equiv _ _ C

/-- **Initial cells.** -/
lemma initCells_sh : (ctxSh d ctx).initCells = ctx.initCells := by
  have h : InitOK (ctxSh d ctx).D = InitOK ctx.D := by
    funext u v
    unfold InitOK
    refine propext (and_congr Iff.rfl (exists_congr fun C => and_congr Iff.rfl (and_congr Iff.rfl ?_)))
    exact forall_congr' fun E => imp_congr Iff.rfl (opInv_sh d ctx ctx.D.inp.y0 E C)
  funext i
  exact congrArg (fun p => GridCells.gcell p ctx.D.E_lo ctx.D.E_hi i.val) h

lemma sharp_sh (y : Torus3D L → ℂ) : (ctxSh d ctx).ySharpOf (shf d y) = shf d (ctx.ySharpOf y) :=
  shf_eq d fun x => by
    classical
    unfold HeatExecCtx.ySharpOf
    exact if_congr (mem_sh d) (congrArg _ (shf_add d ctx.D.y_core_fin x)) (shf_add d y x)

/-- **Child cells.** -/
lemma child_sh (T : Finset (Torus3D L)) (y : Torus3D L → ℂ) (lo hi α : ℝ) :
    (ctxSh d ctx).childSubdivAt (sh d T) (shf d y) lo hi α = ctx.childSubdivAt T y lo hi α := by
  have h : ChildBad (ctxSh d ctx).D ((ctxSh d ctx).ySharpOf (shf d y)) α = ChildBad ctx.D (ctx.ySharpOf y) α := by
    funext u v
    unfold ChildBad
    rw [sharp_sh]
    exact propext (exists_congr fun E => and_congr Iff.rfl (not_congr (opInv_sh d ctx _ E _)))
  funext i
  exact congrArg (fun p => GridCells.bcell p lo hi (childLev ctx.D.inp.κ lo hi α) i.val) h

lemma extList_sh (hB : SmallS ctx.D.inp.B) : (ctxSh d ctx).extCoordList = ctx.extCoordList.map (eX d ctx) := by
  unfold HeatExecCtx.extCoordList
  rw [show unwrappedAnchor (ctxSh d ctx).D.inp.B = unwrappedAnchor ctx.D.inp.B + d from
    anchor_sh d ctx.D.inp.hB_ne hB]
  rw [← sortBy_map (eX d ctx) (f' := fun x : {x // x ∈ (ctxSh d ctx).D.extCoords} =>
    SiteOrd.key (unwrappedAnchor ctx.D.inp.B + d) x.1) fun x => key_shift d _ _]
  refine SiteOrd.sortBy_congr (fun x y h => Subtype.ext (SiteOrd.key_injective _ h)) ?_
  rw [← Finset.map_univ_equiv (eX d ctx)]
  exact toList_perm _ _

end Ctx

/-! ## States -/

section State

variable {L : ℕ} [NeZero L] (d : Torus3D L) {ctx : HeatExecCtx L}

/-- Translated set of exterior sites. -/
abbrev mX (S : Finset {x // x ∈ ctx.D.extCoords}) : Finset {x // x ∈ (ctxSh d ctx).D.extCoords} :=
  S.map (eX d ctx).toEmbedding

/-- **Translated state.** -/
def stSh (r : RichHeatState ctx) : RichHeatState (ctxSh d ctx) where
  status := r.status
  readSet := mX d r.readSet
  yCur := shf d r.yCur
  initLo := r.initLo
  initHi := r.initHi
  rho0 := r.rho0
  E_cur := r.E_cur
  cellLo := r.cellLo
  cellHi := r.cellHi
  tau := r.tau
  beta := r.beta
  level := r.level
  G_full := shG d r.G_full
  isExtra := r.isExtra
  nextPivot := r.nextPivot.map (eX d ctx)
  queue := r.queue.map (Prod.map (eX d ctx) id)
  blockOrigin := r.blockOrigin + d
  blockRevs := mX d r.blockRevs
  revCenters := mX d r.revCenters
  extraCount := r.extraCount
  extraRevCount := r.extraRevCount
  primCount := r.primCount
  primDefectSq := r.primDefectSq
  histH := fun i x => r.histH ((eQ d ctx).symm i) ((eX d ctx).symm x)
  cumScoreInc := fun i => r.cumScoreInc ((eQ d ctx).symm i)
  baseScoreInc := fun i => r.baseScoreInc ((eQ d ctx).symm i)
  phiVal := r.phiVal
  exitExcl := r.exitExcl

lemma T_sh (r : RichHeatState ctx) : (stSh d r).T_ext = sh d r.T_ext := image_sh d ctx r.readSet

lemma mem_mX {S : Finset {x // x ∈ ctx.D.extCoords}} {x : {x // x ∈ ctx.D.extCoords}} :
    eX d ctx x ∈ mX d S ↔ x ∈ S := Finset.mem_map' _

lemma score_st (r : RichHeatState ctx) (β α : ℝ) (i : {w // w ∈ ctx.D.inp.Q}) :
    (ctxSh d ctx).safeRowScore (stSh d r).T_ext (stSh d r).yCur (stSh d r).G_full β α (eQ d ctx i) =
      ctx.safeRowScore r.T_ext r.yCur r.G_full β α i := by
  rw [T_sh]; exact safeRow_sh d ctx _ _ _ β α i

lemma phi_st (r : RichHeatState ctx) (β α : ℝ) :
    (ctxSh d ctx).safeScorePhi (stSh d r).T_ext (stSh d r).yCur (stSh d r).G_full β α =
      ctx.safeScorePhi r.T_ext r.yCur r.G_full β α := by
  rw [T_sh]; exact safePhi_sh d ctx _ _ _ β α

lemma live_sh (r : RichHeatState ctx) (i j : {w // w ∈ ctx.D.inp.Q}) :
    (stSh d r).liveRow (ctxSh d ctx) (eQ d ctx i) (eQ d ctx j) = r.liveRow ctx i j := by
  classical
  unfold RichHeatState.liveRow
  rw [T_sh, act_sh]
  exact if_congr (mem_sh d) (congrArg _ (shG_eqv d r.G_full i j)) rfl

lemma frozen_sh (r : RichHeatState ctx) (i j : {w // w ∈ ctx.D.inp.Q}) :
    (stSh d r).frozenRow (ctxSh d ctx) (eQ d ctx i) (eQ d ctx j) = r.frozenRow ctx i j := by
  classical
  unfold RichHeatState.frozenRow
  by_cases hj : j.1 ∈ ctx.D.extCoords
  · have hj' : (eQ d ctx j).1 ∈ (ctxSh d ctx).D.extCoords := (eX d ctx ⟨j.1, hj⟩).2
    rw [dite_eq_left hj, dite_eq_left hj']
    refine if_congr (mem_mX d (x := ⟨j.1, hj⟩)) ?_ (live_sh d r i j)
    change r.histH ((eQ d ctx).symm (eQ d ctx i)) ((eX d ctx).symm (eX d ctx ⟨j.1, hj⟩)) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · have hj' : (eQ d ctx j).1 ∉ (ctxSh d ctx).D.extCoords := fun h => hj (by
      rw [show (ctxSh d ctx).D.extCoords = sh d ctx.D.extCoords from ext_sh d ctx.D] at h
      exact (mem_sh d).1 h)
    rw [dite_eq_right hj, dite_eq_right hj', live_sh]

/-! ### Tests -/

lemma all_box {p' : {w // w ∈ (ctxSh d ctx).D.inp.Q} → Prop} {p : {w // w ∈ ctx.D.inp.Q} → Prop}
    (h : ∀ i, p' (eQ d ctx i) ↔ p i) : (∀ i, p' i) ↔ ∀ i, p i :=
  ((eQ d ctx).forall_congr_right (q := p')).symm.trans (forall_congr' h)

lemma near_box (i : {w // w ∈ ctx.D.inp.Q}) :
    (eQ d ctx i).1 ∈ heatNearSet (ctxSh d ctx).D.inp ↔ i.1 ∈ heatNearSet ctx.D.inp := near_mem d ctx.D.inp

lemma p1_sh (G : Matrix {w // w ∈ ctx.D.inp.Q} {w // w ∈ ctx.D.inp.Q} ℂ) :
    checkP1 (ctxSh d ctx) (shG d G) = checkP1 ctx G := by
  classical
  unfold checkP1
  refine decide_eq_decide.2 (all_box d fun i => all_box d fun j => ?_)
  refine imp_congr (near_box d i) (imp_congr (near_box d j) ?_)
  change (1 + (torusL1Dist L (i.1 + d) (j.1 + d) : ℝ)) ^ betaPar * _ ≤ _ ↔ _
  rw [l1_shift]
  exact iff_of_eq (congrArg (fun z : ℂ => (1 + (torusL1Dist L i.1 j.1 : ℝ)) ^ betaPar * ‖z‖ ≤
    ctx.D.inp.κ.val * (2 * ctx.D.inp.A_bound)) (shG_eqv d G i j))

lemma p2_sh (r : RichHeatState ctx) : checkP2 (ctxSh d ctx) (stSh d r) = checkP2 ctx r := by
  classical
  unfold checkP2
  refine decide_eq_decide.2 (all_box d fun i => imp_congr (near_box d i) ?_)
  have h : lpNorm4 ((stSh d r).frozenRow (ctxSh d ctx) (eQ d ctx i)) = lpNorm4 (r.frozenRow ctx i) := by
    unfold lpNorm4
    rw [← Equiv.sum_comp (eQ d ctx)]
    simp only [frozen_sh]
  rw [h]; exact Iff.rfl

lemma p4_sh (T : Finset (Torus3D L)) (y : Torus3D L → ℂ) (G : Matrix {w // w ∈ ctx.D.inp.Q} {w // w ∈ ctx.D.inp.Q} ℂ)
    (β α : ℝ) : checkP4 (ctxSh d ctx) (sh d T) (shf d y) (shG d G) β α = checkP4 ctx T y G β α := by
  classical
  unfold checkP4
  refine decide_eq_decide.2 (all_box d fun i => ?_)
  rw [safeRow_sh]; exact Iff.rfl

lemma select_sh (r : RichHeatState ctx) (x : {w // w ∈ ctx.D.extCoords}) :
    selectPrimaryOrFail (ctxSh d ctx) (stSh d r) (eX d ctx x) = stSh d (selectPrimaryOrFail ctx r x) := by
  classical
  have hU : heatDefect ((ctxSh d ctx).D.inp.b_ext (eX d ctx x).1) (ctxSh d ctx).D.inp.t ((ctxSh d ctx).D.inp.r_ext (eX d ctx x).1)
      ((stSh d r).G_full (extInQ (ctxSh d ctx).D (eX d ctx x)) (extInQ (ctxSh d ctx).D (eX d ctx x))) =
      heatDefect (ctx.D.inp.b_ext x.1) ctx.D.inp.t (ctx.D.inp.r_ext x.1) (r.G_full (extInQ ctx.D x) (extInQ ctx.D x)) := by
    rw [extInQ_sh, show (stSh d r).G_full (eQ d ctx (extInQ ctx.D x)) (eQ d ctx (extInQ ctx.D x)) = _ from
      shG_eqv d r.G_full _ _]
    rw [show (ctxSh d ctx).D.inp.b_ext (eX d ctx x).1 = ctx.D.inp.b_ext x.1 from shf_add d _ x.1,
      show (ctxSh d ctx).D.inp.r_ext (eX d ctx x).1 = ctx.D.inp.r_ext x.1 from shf_add d _ x.1]
    rfl
  unfold selectPrimaryOrFail
  dsimp only
  rw [hU]
  by_cases h : r.primDefectSq + ‖heatDefect (ctx.D.inp.b_ext x.1) ctx.D.inp.t (ctx.D.inp.r_ext x.1)
      (r.G_full (extInQ ctx.D x) (extInQ ctx.D x))‖ ^ 2 ≤ ctx.D.inp.κ.val * ctx.D.inp.t ^ (-1 + (26 / 100 : ℝ) * deltaPar)
  · rw [ite_eq_left h]; exact ite_eq_left h
  · rw [ite_eq_right h]; exact ite_eq_right h

lemma pop_sh (S : Finset {x // x ∈ ctx.D.extCoords}) : ∀ q : List ({x // x ∈ ctx.D.extCoords} × ℕ),
    popUnreadQueue (ctxSh d ctx) (mX d S) (q.map (Prod.map (eX d ctx) id)) =
      (popUnreadQueue ctx S q).map (Prod.map (Prod.map (eX d ctx) id) (List.map (Prod.map (eX d ctx) id)))
  | [] => rfl
  | (x, k) :: q => by
    change (if eX d ctx x ∈ mX d S then _ else _) = Option.map _ (if x ∈ S then _ else _)
    by_cases h : x ∈ S
    · rw [ite_eq_left h, ite_eq_left ((mem_mX d).2 h)]; exact pop_sh S q
    · rw [ite_eq_right h, ite_eq_right fun h' => h ((mem_mX d).1 h')]; rfl

/-! ### Search for a pivot -/

lemma high_sh (hB : SmallS ctx.D.inp.B) (r : RichHeatState ctx) (β τ : ℝ) :
    highAt (ctxSh d ctx) (stSh d r) β τ = (highAt ctx r β τ).map (eX d ctx) := by
  classical
  unfold highAt
  rw [extList_sh d ctx hB, List.find?_map]
  congr 1
  refine congrArg (fun p => List.find? p ctx.extCoordList) (funext fun x => decide_eq_decide.2 ?_)
  refine and_congr (not_congr (mem_mX d)) ?_
  rw [extInQ_sh, score_st]; exact Iff.rfl

lemma ridge_map {α β : Type*} (e : α → β) (g : ℝ → ℝ → Option α) (b τ τn : ℝ) :
    ridgeOf (fun x y => (g x y).map e) b τ τn = (ridgeOf g b τ τn).map fun p => (p.1, p.2.1, e p.2.2) := by
  classical
  unfold ridgeOf
  simp only [Option.isSome_map]
  split_ifs
  · rw [Option.map_map, Option.map_map]; rfl
  · rw [Option.map_map, Option.map_map]; rfl
  · rfl

lemma ridge_sh (hB : SmallS ctx.D.inp.B) (r : RichHeatState ctx) (τn : ℝ) :
    ridgePick (ctxSh d ctx) (stSh d r) τn = (ridgePick ctx r τn).map fun p => (p.1, p.2.1, eX d ctx p.2.2) := by
  unfold ridgePick
  rw [← ridge_map]
  exact congrArg (fun g => ridgeOf g r.beta r.tau τn) (funext fun x => funext fun y => high_sh d hB r x y)

/-! ### Levels -/

lemma child_state_sh (r : RichHeatState ctx) (p : ℝ × ℝ) (τ : ℝ) :
    advanceChildState (ctxSh d ctx) (stSh d r) p τ = stSh d (advanceChildState ctx r p τ) := by
  have hG : (cutSchrodingerMat L (ctxSh d ctx).D.inp.Q (stSh d r).yCur ((p.1 + p.2) / 2))⁻¹ =
      shG d (cutSchrodingerMat L ctx.D.inp.Q r.yCur ((p.1 + p.2) / 2))⁻¹ := cutInv_sh d _ _ _
  unfold advanceChildState
  dsimp only
  rw [hG, T_sh, show (stSh d r).yCur = shf d r.yCur from rfl, safePhi_sh]
  rfl

lemma child_fail_sh (r : RichHeatState ctx) (p : ℝ × ℝ) (τ : ℝ) :
    advanceChildFail (ctxSh d ctx) (stSh d r) p τ ↔ advanceChildFail ctx r p τ := by
  unfold advanceChildFail
  dsimp only
  rw [child_state_sh, p2_sh, T_sh]
  rw [show checkP1 (ctxSh d ctx) (stSh d (advanceChildState ctx r p τ)).G_full = _ from p1_sh d _]
  rw [show checkP4 (ctxSh d ctx) (sh d r.T_ext) (stSh d r).yCur (stSh d (advanceChildState ctx r p τ)).G_full 0
    ((stSh d r).rho0 * τ) = _ from p4_sh d _ _ _ _ _]
  exact Iff.rfl

end State

end

end Anderson3D.PrefixRule
