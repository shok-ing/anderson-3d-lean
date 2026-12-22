import Anderson3D.PrefixLimLevel

/-!
# One query near the limit

* `mid_wk` : the state right after a query has the right inverse.
* `pullSt_mid`, `tc_mid` : this state in the chart, and near the limit.
* `stable_spatial`, `stable_fail` : the stop tests are stable.
* `tc_step` : one step of the run keeps states tame.
-/

namespace Anderson3D.PrefixLim

open Filter Topology Set Matrix
open scoped ComplexOrder
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.PrefixTree Anderson3D.HeatExec Anderson3D.AdaptiveHeat
open Anderson3D.HeatScores Anderson3D.HeatDynamics Anderson3D.GapBIn Anderson3D.PrefixRule
open AndersonTools AndersonTools.Traces AndersonTools.Freedman

noncomputable section

attribute [ext] CS

/-! ## The state after a query -/

/-- **The state after a query has the right inverse.** -/
theorem mid_wk {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} {r : RichHeatState ctx} (hr : RichInvariant ctx r) (hact : r.status = .active)
    {c : {x // x ∈ ctx.D.extCoords}} (hnp : r.nextPivot = some c) (hcn : c ∉ r.readSet) (s : Bool) : Wk (richStepMid ctx r c s) := by
  classical
  have ht0 := ctx.D.inp.ht_pos; have ht1 := ctx.ht1
  have hnd : r.status ≠ .deadBranch := by rw [hact]; decide
  have hy := hr.y_props ctx
  have hτ_le1 : r.tau ≤ 1 := hr.hparams.2.2.2.2.2.trans (by
    cases h : r.level with
    | zero => simp [scheduleTau]
    | succ k => rw [scheduleTau_eq_pow ctx.D.inp.t (k + 1) (by omega)]; exact pow_le_one₀ ht0.le ht1)
  have hα_pos : 0 < r.rho0 * r.tau := mul_pos hr.hparams.1 hr.hparams.2.2.2.1
  have hαCG : (r.rho0 * r.tau) * (ctx.D.inp.t ^ (5500 : ℕ) / r.rho0) ≤ ctx.D.inp.t ^ (5500 : ℕ) := by
    rw [show (r.rho0 * r.tau) * (ctx.D.inp.t ^ (5500 : ℕ) / r.rho0) = r.tau * ctx.D.inp.t ^ (5500 : ℕ) by field_simp [hr.hparams.1.ne']]
    exact mul_le_of_le_one_left (pow_nonneg ht0.le _) hτ_le1
  have hcnotT : c.1 ∉ r.T_ext := fun hT => by
    rcases Finset.mem_image.mp hT with ⟨w, hw, hweq⟩; exact hcn (Subtype.ext hweq.symm ▸ hw)
  have hcA : c.1 ∈ ctx.D.inp.A0 \ r.T_ext :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp c.2).1).1, hcnotT⟩
  have hyc : r.yCur c.1 = (ctx.D.inp.b_ext c.1 : ℂ) - (ctx.D.inp.t : ℂ) * ctx.D.inp.r_ext c.1 := by
    rw [hr.hy_out c.1 hcnotT]; exact (ctx.D.hr_ext c.1 c.2).2.2
  have hM := hr.regMat_posDef ctx hnd
  have hsc_le : ∀ i, rowScore (cutBoxX ctx.D.inp.Q r.yCur _ _ r.G_full) (weightedGreenCol (cutBoxD ctx.D.inp.Q r.yCur) _ r.G_full)
      r.beta (r.rho0 * r.tau) hM i ≤ 8 * ctx.l := fun i => by
    have h := hr.hP4 (Or.inl hact) i.1; unfold HeatExecCtx.safeRowScore at h; rwa [dite_eq_left hM, dite_eq_left i.2] at h
  have hpkg := (heat_single_step_package ctx.D ctx.ht_ok ctx.hpos r.T_ext hr.hT_sub hr.hT_card r.yCur r.E_cur r.G_full
    (div_nonneg (pow_nonneg ht0.le _) hr.hparams.1.le) hr.hparams.2.2.1 hα_pos hαCG
    hy.2.1 hy.2.2 (hr.hinv hnd).1 (hr.hinv hnd).2.1 (hr.hinv hnd).2.2 (hr.hG_op (Or.inl hact))
    c hcA hyc (hr.hpiv_loc hact c hnp).1 (hr.hP1 (Or.inl hact)) (hr.col_l4_le ctx hact c) hM hsc_le).1 s
  have hT' : (richStepMid ctx r c s).T_ext = insert c.1 r.T_ext := by
    unfold RichHeatState.T_ext; rw [mid_read, Finset.image_insert]
  refine ⟨?_, ?_, ?_, ?_, hpkg.2.1⟩
  · have h1 : (richStepMid ctx r c s).T_ext.card ≤ ctx.N := by
      calc (richStepMid ctx r c s).T_ext.card ≤ (richStepMid ctx r c s).readSet.card := Finset.card_image_le
        _ ≤ r.readSet.card + 1 := by rw [mid_read]; exact Finset.card_insert_le _ _
        _ ≤ ctx.N := (hr.hcnts hact).1
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.rpow_nonneg ht0.le _))
  · intro x hx
    rw [hT'] at hx
    rcases Finset.mem_insert.mp hx with rfl | hrest
    · exact (hr.hpiv_loc hact c hnp).1
    · exact hr.hT_loc x hrest
  · intro x hx
    rw [hT'] at hx
    have hne : x ≠ c.1 := fun h => hx (Finset.mem_insert.mpr (Or.inl h))
    rw [mid_y, Function.update_of_ne hne]
    exact hr.hy_out x fun h => hx (Finset.mem_insert.mpr (Or.inr h))
  · intro x hx
    rw [hT'] at hx
    rw [mid_y]
    by_cases hxc : x = c.1
    · rw [hxc, Function.update_self]; exact Complex.ofReal_im _
    · rw [Function.update_of_ne hxc]
      exact (hr.hy_T x ((Finset.mem_insert.1 hx).resolve_left hxc)).2

/-! ## The state after a query in the chart -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Reversal bit. -/
def revB (b s : Bool) : Bool := if b = true then !s else s

lemma revB_eq (b : ℝ) (s : Bool) : heatIsReversal b s = revB (decide (0 ≤ b)) s := by
  unfold heatIsReversal revB; simp only [decide_eq_true_eq]

/-- Queue after a query. -/
def midQ (q : List (n × ℕ)) (x : Bool) (S : Finset n) (ord : List n) (d : n → ℕ) (hop : ℕ) (lr : Bool) : List (n × ℕ) :=
  (if x = true then q.tail else q) ++ if lr = true then
    (ord.filter fun w => decide (w ∉ S ∧ d w ≤ hop)).map fun w => (w, (if x = true then headK q else 0) + 1) else []

/-- Size of the reply. -/
def magC (lam tf : ℝ) (s : Bool) : ℂ := ((if s then heatTargetMag lam tf else -heatTargetMag lam tf : ℝ) : ℂ)

/-- State after a query, in the chart; the inverse is an argument. -/
def midCS {L : ℕ} [NeZero L] (ctx : HeatExecCtx L) (e : n ≃ {z // z ∈ ctx.D.inp.Q}) (r : RichHeatState ctx) (i : n) (s : Bool)
    (G' : Matrix n n ℂ) : CS n :=
  { pullSt e r with
    read := insert i (pullSt e r).read
    piv := none
    queue := midQ (pullSt e r).queue (pullSt e r).extra (insert i (pullSt e r).read) (ctx.extCoordList.map (pe e))
      (fun w => torusL1Dist L (e w).1 (e i).1) (Nat.ceil (ctx.D.inp.t ^ (-uPar)))
      (decide (ctx.D.inp.t ^ aPar < ctx.D.inp.lam) && revB (decide (0 ≤ ctx.D.inp.b_ext (e i).1)) s)
    revC := if revB (decide (0 ≤ ctx.D.inp.b_ext (e i).1)) s = true then insert i (pullSt e r).revC else (pullSt e r).revC
    eC := if (pullSt e r).extra = true then (pullSt e r).eC + 1 else (pullSt e r).eC
    eR := if ((pullSt e r).extra && revB (decide (0 ≤ ctx.D.inp.b_ext (e i).1)) s) = true then (pullSt e r).eR + 1 else (pullSt e r).eR
    y := Function.update (pullSt e r).y i (magC ctx.D.inp.lam ctx.D.inp.t_f s)
    G := G'
    pd := if (pullSt e r).extra = true then (pullSt e r).pd else (pullSt e r).pd +
      ‖heatDefect (ctx.D.inp.b_ext (e i).1) ctx.D.inp.t (ctx.D.inp.r_ext (e i).1) ((pullSt e r).G i i)‖ ^ 2
    hist := if (tabC e ctx.D.inp.A0 i && decide (i ∉ (pullSt e r).read)) = true then
        Matrix.of fun a b => if b = i then (Real.sqrt ctx.D.inp.t : ℂ) * (pullSt e r).G a i else (pullSt e r).hist a b
      else Matrix.of fun a b => if b = i then 0 else (pullSt e r).hist a b }

omit [Fintype n] in
/-- **The state after a query in the chart.** -/
theorem pullSt_mid {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} (e : n ≃ {z // z ∈ ctx.D.inp.Q}) (r : RichHeatState ctx)
    (c : {x // x ∈ ctx.D.extCoords}) (s : Bool) :
    pullSt e (richStepMid ctx r c s) = midCS ctx e r (pe e c) s (pullSt e (richStepMid ctx r c s)).G := by
  classical
  have hv : (e (pe e c)).1 = c.1 := e_pe_val e c
  have hQ : extInQ ctx.D c = e (pe e c) := (e_pe e c).symm
  have hrd : (pullSt e (richStepMid ctx r c s)).read = insert (pe e c) (pullSt e r).read := by
    change (richStepMid ctx r c s).readSet.map (pe e) = _
    rw [mid_read, Finset.map_insert]; rfl
  have hlr : LateRev ctx c s ↔ (decide (ctx.D.inp.t ^ aPar < ctx.D.inp.lam) &&
      revB (decide (0 ≤ ctx.D.inp.b_ext (e (pe e c)).1)) s) = true := by
    rw [hv, ← revB_eq, Bool.and_eq_true, decide_eq_true_eq]
  refine CS.ext rfl hrd rfl ?_ rfl rfl ?_ rfl ?_ rfl rfl rfl rfl rfl ?_ rfl rfl rfl ?_ ?_
  · -- queue
    change (richStepMid ctx r c s).queue.map (Prod.map (pe e) id) = midQ _ _ _ _ _ _ _
    rw [mid_queue, List.map_append]
    unfold midQ
    have h1 : headK (r.queue.map (Prod.map (pe e) id)) = headK r.queue := by cases r.queue <;> rfl
    refine congrArg₂ (· ++ ·) ?_ ?_
    · change _ = if r.isExtra = true then (r.queue.map _).tail else r.queue.map _
      split_ifs
      · exact List.map_tail
      · rfl
    · by_cases h : LateRev ctx c s
      · rw [ite_eq_left h, ite_eq_left (hlr.1 h), List.map_map]
        unfold nearQ
        rw [List.filter_map, List.map_map]
        change _ = ((ctx.extCoordList.filter _).map fun w => (pe e w, (if r.isExtra = true then headK (r.queue.map _) else 0) + 1))
        rw [h1]
        refine congrArg (List.map _) (congrArg (fun p => List.filter p ctx.extCoordList) (funext fun w => decide_eq_decide.2 ?_))
        refine and_congr (not_congr ?_) ?_
        · rw [← hrd, ← mid_read r c s]; exact (Finset.mem_map' (pe e)).symm
        · rw [Nat.cast_le]
          change _ ↔ torusL1Dist L (e (pe e w)).1 (e (pe e c)).1 ≤ _
          rw [e_pe_val, hv]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (hlr.2 h')]; rfl
  · change (richStepMid ctx r c s).revCenters.map (pe e) = _
    change _ = if revB (decide (0 ≤ ctx.D.inp.b_ext (e (pe e c)).1)) s = true then insert (pe e c) (r.revCenters.map (pe e)) else r.revCenters.map (pe e)
    rw [mid_centers, revB_eq, ← hv]
    split_ifs
    · rw [Finset.map_insert]
    · rfl
  · change (richStepMid ctx r c s).extraRevCount = _
    rw [mid_erc, revB_eq, ← hv]
    exact if_congr (Bool.and_eq_true _ _ ▸ Iff.rfl) rfl rfl
  · funext j
    change (richStepMid ctx r c s).yCur (e j).1 = Function.update (β := fun _ => ℂ) (pullSt e r).y (pe e c) (magC ctx.D.inp.lam ctx.D.inp.t_f s) j
    rw [mid_y, Function.update_apply, Function.update_apply]
    exact if_congr ⟨fun h => e.injective (Subtype.ext (h.trans hv.symm)), fun h => by rw [h, hv]⟩ rfl rfl
  · change (richStepMid ctx r c s).primDefectSq = _
    rw [mid_def, hQ, ← hv]; rfl
  · ext a j
    have hlive : r.liveRow ctx (e a) (e (pe e c)) = if (tabC e ctx.D.inp.A0 (pe e c) && decide (pe e c ∉ (pullSt e r).read)) = true then
        (Real.sqrt ctx.D.inp.t : ℂ) * (pullSt e r).G a (pe e c) else 0 := by
      unfold RichHeatState.liveRow
      refine if_congr ?_ rfl rfl
      rw [Finset.mem_sdiff, Bool.and_eq_true, decide_eq_true_eq, mem_read_pullSt]
      exact and_congr (by simp [tabC]) Iff.rfl
    have h2 : (pullSt e (richStepMid ctx r c s)).hist a j = if j = pe e c then r.liveRow ctx (e a) (e (pe e c)) else (pullSt e r).hist a j := by
      change (if h : (e j).1 ∈ ctx.D.extCoords then (richStepMid ctx r c s).histH (e a) ⟨(e j).1, h⟩ else 0) =
        if j = pe e c then _ else if h : (e j).1 ∈ ctx.D.extCoords then r.histH (e a) ⟨(e j).1, h⟩ else 0
      by_cases hj : j = pe e c
      · rw [ite_eq_left hj, hj]
        have hx : (e (pe e c)).1 ∈ ctx.D.extCoords := by rw [hv]; exact c.2
        rw [dite_eq_left hx, mid_hist, ite_eq_left (Subtype.ext hv), hQ]
      · rw [ite_eq_right hj]
        by_cases hx : (e j).1 ∈ ctx.D.extCoords
        · rw [dite_eq_left hx, dite_eq_left hx, mid_hist, ite_eq_right fun h => hj ?_]
          exact e.injective (Subtype.ext ((congrArg Subtype.val h).trans hv.symm))
        · rw [dite_eq_right hx, dite_eq_right hx]
    rw [h2, hlive]
    unfold midCS
    dsimp only
    split_ifs with q1 q2 q2
    · rw [Matrix.of_apply, ite_eq_left q1]
    · rw [Matrix.of_apply, ite_eq_left q1]
    · rw [Matrix.of_apply, ite_eq_right q1]
    · rw [Matrix.of_apply, ite_eq_right q1]

/-! ## The state after a query near the limit -/

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} {L : ℝ → X → ℕ} [∀ κ x, NeZero (L κ x)]
  {ctx : ∀ κ x, HeatExecCtx (L κ x)} {e : ∀ κ x, n ≃ {z // z ∈ (ctx κ x).D.inp.Q}} {a₀ b₀ : ℝ}
  {r r' : ∀ κ x, RichHeatState (ctx κ x)}

omit [Fintype n] [DecidableEq n] in
/-- A stable family of tests at a stable number. -/
lemma stable_at {m : ℝ → X → ℕ} (hm : StableOn l C m) {P : ℕ → ℝ → X → Bool} (hP : ∀ m, StableOn l C (P m)) :
    StableOn l C fun κ x => P (m κ x) κ x :=
  (loc_stable _).cases hm fun k C1 h1 h2 => ((hP k).mono h1).congr fun κ hκ => (h2 κ hκ).mono fun x q => by rw [q]

lemma continuous_magC (s : Bool) : Continuous fun p : ℝ × ℝ => magC p.1 p.2 s := by
  unfold magC
  refine Complex.continuous_ofReal.comp ?_
  cases s
  · exact continuous_heatTargetMag.neg
  · exact continuous_heatTargetMag

/-- **The state after a query is tame.** -/
theorem tc_mid [∀ κ, NeBot (l κ)] (hc : TCtx l C ctx e a₀ b₀) (h : TC l C fun κ x => pullSt (e κ x) (r κ x)) {i : n} {s : Bool}
    (hr : ∀ κ ∈ C, ∀ᶠ x in l κ, ∃ c, pe (e κ x) c = i ∧ r' κ x = richStepMid (ctx κ x) (r κ x) c s)
    (hw : CE C fun κ => ∀ᶠ x in l κ, Wk (r' κ x)) : TC l C fun κ x => pullSt (e κ x) (r' κ x) := by
  classical
  have hp : ∀ κ ∈ C, ∀ᶠ x in l κ, midCS (ctx κ x) (e κ x) (r κ x) i s (pullSt (e κ x) (r' κ x)).G = pullSt (e κ x) (r' κ x) := fun κ hκ =>
    (hr κ hκ).mono fun x ⟨c, h1, h2⟩ => by rw [h2, ← h1]; exact (pullSt_mid (e κ x) (r κ x) c s).symm
  have hb : StableOn l C fun κ x => revB (decide (0 ≤ (ctx κ x).D.inp.b_ext (e κ x i).1)) s :=
    ((hc.rev i).map fun b => revB b s).congr fun κ hκ => (hr κ hκ).mono fun x ⟨c, h1, _⟩ => by
      have h2 : (e κ x i).1 ∈ (ctx κ x).D.extCoords := by rw [← h1, e_pe_val]; exact c.2
      simp only [h2, true_and]
  have hrd := h.read.map (insert i)
  have hy : TameOn l C fun κ x => Function.update (β := fun _ => ℂ) (pullSt (e κ x) (r κ x)).y i (magC (ctx κ x).D.inp.lam (ctx κ x).D.inp.t_f s) :=
    h.y.map₂ ((hc.lam.prodMk hc.tf).map_continuous (continuous_magC s)) (g := fun a b => Function.update (β := fun _ => ℂ) a i b)
      (continuous_fst.update i continuous_snd)
  have hG : TameOn l C fun κ x => (pullSt (e κ x) (r' κ x)).G :=
    tame_G hc (hy.congr fun κ hκ => (hp κ hκ).mono fun x q => congrArg CS.y q)
      (TameOn.congr (h.cell.map fun q => q.2.2.2).tame fun κ hκ => (hp κ hκ).mono fun x q => congrArg CS.E q) hw
  have hist : TameOn l C fun κ x => if (tabC (e κ x) (ctx κ x).D.inp.A0 i && decide (i ∉ (pullSt (e κ x) (r κ x)).read)) = true then
        Matrix.of fun a b => if b = i then (Real.sqrt (ctx κ x).D.inp.t : ℂ) * (pullSt (e κ x) (r κ x)).G a i else (pullSt (e κ x) (r κ x)).hist a b
      else Matrix.of fun a b => if b = i then 0 else (pullSt (e κ x) (r κ x)).hist a b := by
    refine (loc_tame _).cases ((hc.A.prodMk h.read).map fun p => p.1 i && decide (i ∉ p.2)) fun b C1 h1 hb => ?_
    cases b
    · refine ((h.hist.mono h1).map_continuous (g := fun M : Matrix n n ℂ => Matrix.of fun a b => if b = i then 0 else M a b)
        (continuous_matrix fun a b => ?_)).congr fun κ hκ => (hb κ hκ).mono fun x q => (ite_eq_right (by
          dsimp only at q; rw [q]; exact Bool.false_ne_true)).symm
      simp only [Matrix.of_apply]
      split_ifs
      · exact continuous_const
      · exact continuous_id.matrix_elem a b
    · refine (((hc.t.mono h1).prodMk ((h.G.mono h1).prodMk (h.hist.mono h1))).map_continuous (g := fun p : ℝ × (Matrix n n ℂ × Matrix n n ℂ) =>
        Matrix.of fun a b => if b = i then (Real.sqrt p.1 : ℂ) * p.2.1 a i else p.2.2 a b)
        (continuous_matrix fun a b => ?_)).congr fun κ hκ => (hb κ hκ).mono fun x q => (ite_eq_left q).symm
      simp only [Matrix.of_apply]
      split_ifs
      · exact (Complex.continuous_ofReal.comp continuous_fst.sqrt).mul ((continuous_fst.comp continuous_snd).matrix_elem a i)
      · exact (continuous_snd.comp continuous_snd).matrix_elem a b
  have hpd : TameOn l C fun κ x => if (pullSt (e κ x) (r κ x)).extra = true then (pullSt (e κ x) (r κ x)).pd else (pullSt (e κ x) (r κ x)).pd +
      ‖heatDefect ((ctx κ x).D.inp.b_ext (e κ x i).1) (ctx κ x).D.inp.t ((ctx κ x).D.inp.r_ext (e κ x i).1) ((pullSt (e κ x) (r κ x)).G i i)‖ ^ 2 :=
    TameOn.ite h.extra (h.pd.mono fun _ q => q.1) ((h.pd.map₂ ((((hc.bx i).prodMk hc.t).prodMk ((hc.rx i).prodMk (h.G.map_continuous
      (continuous_id.matrix_elem i i)))).map_continuous ((continuous_norm.comp continuous_defect).pow 2)) continuous_add).mono fun _ q => q.1)
  have hq : StableOn l C fun κ x => (midCS (ctx κ x) (e κ x) (r κ x) i s (pullSt (e κ x) (r' κ x)).G).queue :=
    (((h.queue.prodMk h.extra).prodMk hrd).prodMk (((hc.ord.prodMk (StableOn.pi fun w => hc.dist w i)).prodMk hc.hop).prodMk
      (hc.late.prodMk hb))).map fun p => midQ p.1.1.1 p.1.1.2 p.1.2 p.2.1.1.1 p.2.1.1.2 p.2.1.2 (p.2.2.1 && p.2.2.2)
  have key : TC l C fun κ x => midCS (ctx κ x) (e κ x) (r κ x) i s (pullSt (e κ x) (r' κ x)).G :=
    { h with
      read := hrd
      piv := stableOn_const _
      queue := hq
      revC := (h.revC.prodMk hb).map fun p => if p.2 = true then insert i p.1 else p.1
      eC := (h.eC.prodMk h.extra).map fun p => if p.2 = true then p.1 + 1 else p.1
      eR := (h.eR.prodMk (h.extra.prodMk hb)).map fun p => if (p.2.1 && p.2.2) = true then p.1 + 1 else p.1
      y := hy
      G := hG
      pd := hpd
      hist := hist }
  exact key.congr hp

/-! ## Stop tests -/

omit [DecidableEq n] in
/-- Too many reversal centres in one ball. -/
theorem stable_spatial (hc : TCtx l C ctx e a₀ b₀) {S : ℝ → X → Finset n} (hS : StableOn l C S) :
    StableOn l C fun κ x => decide (∃ j, (ctx κ x).D.inp.B0 < ((S κ x).filter fun w =>
      (torusL1Dist (L κ x) (e κ x w).1 (e κ x j).1 : ℝ) ≤ 10 * (ctx κ x).D.inp.t ^ (-chiPar)).card) := by
  classical
  have h1 : StableOn l C fun κ x (w j : n) => decide ((torusL1Dist (L κ x) (e κ x w).1 (e κ x j).1 : ℝ) ≤
      10 * (ctx κ x).D.inp.t ^ (-chiPar)) := StableOn.pi fun w => StableOn.pi fun j => stable_at (hc.dist w j) hc.sr
  refine ((hS.prodMk hc.B0).prodMk h1).map (fun p => decide (∃ j, p.1.2 < (p.1.1.filter fun w => p.2 w j = true).card)) |>.congr
    fun κ _ => Eventually.of_forall fun x => ?_
  simp only [decide_eq_true_eq]

/-- The numerical stop test. -/
theorem stable_fail [∀ κ, NeBot (l κ)] (hc : TCtx l C ctx e a₀ b₀) (h : TC l C fun κ x => pullSt (e κ x) (r κ x))
    (hw : CE C fun κ => ∀ᶠ x in l κ, Wk (r κ x)) :
    StableOn l C fun κ x => open Classical in decide (richStepNumFailCond (ctx κ x) (r κ x)) := by
  classical
  have h1 := stable_at (P := fun m κ x => decide ((ctx κ x).D.inp.t ^ (-(4 / 1000 : ℝ)) ≤ (m : ℝ))) (h.revC.map Finset.card) hc.s4
  have h2 := stable_at (P := fun m κ x => decide ((ctx κ x).D.inp.t ^ (-(5 / 1000 : ℝ)) ≤ (m : ℝ))) h.eC hc.s5
  have h3 := stable_at (P := fun m κ x => decide ((ctx κ x).D.inp.t ^ (-(1 / (10 : ℝ) ^ 9)) ≤ (m : ℝ))) h.eR hc.s9
  have h4 := (stable_P1 hc h.G).prodMk ((stable_P2 hc h).prodMk (stable_P4 hc h hw h.par))
  refine ((hc.late.prodMk (h1.prodMk (h2.prodMk h3))).prodMk (h4.prodMk (hc.N.prodMk (h.read.map Finset.card)))).map (fun p =>
    decide ((p.1.1 = true ∧ (p.1.2.1 = true ∨ p.1.2.2.1 = true ∨ p.1.2.2.2 = true)) ∨ p.2.1.1 = false ∨ p.2.1.2.1 = false ∨
      p.2.1.2.2 = false ∨ p.2.2.1 ≤ p.2.2.2)) |>.congr fun κ _ => Eventually.of_forall fun x => decide_eq_decide.2 ?_
  unfold richStepNumFailCond
  simp only [decide_eq_true_eq]
  rw [show (pullSt (e κ x) (r κ x)).revC.card = (r κ x).revCenters.card from Finset.card_map _,
    show (pullSt (e κ x) (r κ x)).read.card = (r κ x).readSet.card from Finset.card_map _]
  exact Iff.rfl

/-! ## The queue -/

/-- First unread entry. -/
def popC (S : Finset n) : List (n × ℕ) → Option ((n × ℕ) × List (n × ℕ))
  | [] => none
  | (x, d) :: tl => if x ∈ S then popC S tl else some ((x, d), tl)

omit [Fintype n] in
lemma pop_pullSt {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} (e : n ≃ {z // z ∈ ctx.D.inp.Q}) (S : Finset {x // x ∈ ctx.D.extCoords}) :
    ∀ q : List ({x // x ∈ ctx.D.extCoords} × ℕ), popC (S.map (pe e)) (q.map (Prod.map (pe e) id)) =
      (popUnreadQueue ctx S q).map (Prod.map (Prod.map (pe e) id) (List.map (Prod.map (pe e) id)))
  | [] => rfl
  | (x, d) :: tl => by
    have h := pop_pullSt e S tl
    change (if pe e x ∈ S.map (pe e) then _ else _) = Option.map _ (if x ∈ S then _ else _)
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx, ite_eq_left ((Finset.mem_map' _).2 hx)]; exact h
    · rw [ite_eq_right hx, ite_eq_right fun h => hx ((Finset.mem_map' _).1 h)]; rfl

/-! ## One step -/

/-- State after the query at the pivot, before the tests. -/
def midO {L : ℕ} [NeZero L] (ctx : HeatExecCtx L) (r : RichHeatState ctx) (s : Bool) : RichHeatState ctx :=
  match r.nextPivot with
  | none => r
  | some c => richStepMid ctx r c s

/-- **One step of the run keeps states tame.** -/
theorem tc_step [∀ κ, NeBot (l κ)] (hc : TCtx l C ctx e a₀ b₀) {a : ∀ κ x, Addr (ctx κ x)}
    (ha : ∀ j, StableOn l C fun κ x => slot (a κ x) j) (h : TC l C fun κ x => pullSt (e κ x) (r κ x)) {i : n} {s : Bool}
    (hr : ∀ κ ∈ C, ∀ᶠ x in l κ, ∃ c, pe (e κ x) c = i ∧ (r κ x).nextPivot = some c ∧ (r κ x).status = .active ∧ c ∉ (r κ x).readSet ∧
      RichInvariant (ctx κ x) (r κ x) ∧ r' κ x = richStepWith (ctx κ x) (a κ x) (r κ x) c s) :
    TC l C fun κ x => pullSt (e κ x) (r' κ x) := by
  classical
  have hw : ∀ κ ∈ C, ∀ᶠ x in l κ, Wk (midO (ctx κ x) (r κ x) s) := fun κ hκ => (hr κ hκ).mono fun x ⟨c, _, h2, h3, h4, h5, _⟩ => by
    unfold midO; rw [h2]; exact mid_wk h5 h3 h2 h4 s
  have hm : TC l C fun κ x => pullSt (e κ x) (midO (ctx κ x) (r κ x) s) :=
    tc_mid hc h (i := i) (s := s) (fun κ hκ => (hr κ hκ).mono fun x ⟨c, h1, h2, _⟩ => ⟨c, h1, by unfold midO; rw [h2]⟩) (.of_forall hw)
  have hr' : ∀ κ ∈ C, ∀ᶠ x in l κ, r' κ x =
      if (ctx κ x).D.inp.t ^ aPar < (ctx κ x).D.inp.lam ∧ (∃ j, (ctx κ x).D.inp.B0 < ((pullSt (e κ x) (midO (ctx κ x) (r κ x) s)).revC.filter fun w =>
          (torusL1Dist (L κ x) (e κ x w).1 (e κ x j).1 : ℝ) ≤ 10 * (ctx κ x).D.inp.t ^ (-chiPar)).card) then
        { midO (ctx κ x) (r κ x) s with status := .spatialFail }
      else if richStepNumFailCond (ctx κ x) (midO (ctx κ x) (r κ x) s) then { midO (ctx κ x) (r κ x) s with status := .numFail }
      else match popUnreadQueue (ctx κ x) (midO (ctx κ x) (r κ x) s).readSet (midO (ctx κ x) (r κ x) s).queue with
        | some ((y, d), q) => { midO (ctx κ x) (r κ x) s with status := .active, isExtra := true, nextPivot := some y, queue := (y, d) :: q }
        | none => advanceLevels (ctx κ x) (a κ x) ((ctx κ x).J_max - (midO (ctx κ x) (r κ x) s).level)
            { midO (ctx κ x) (r κ x) s with status := .active, queue := [], blockRevs := ∅ } := fun κ hκ =>
    (hr κ hκ).mono fun x ⟨c, _, h2, _, _, _, h6⟩ => by
      have e1 : midO (ctx κ x) (r κ x) s = richStepMid (ctx κ x) (r κ x) c s := by unfold midO; rw [h2]
      rw [h6, e1]
      unfold richStepWith
      refine if_congr ?_ rfl (if_congr Iff.rfl rfl ?_)
      swap
      · cases popUnreadQueue (ctx κ x) (richStepMid (ctx κ x) (r κ x) c s).readSet (richStepMid (ctx κ x) (r κ x) c s).queue <;> rfl
      unfold HeatBranchState.spatialStopTriggered
      rw [decide_eq_true_eq]
      refine and_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨z, hz, h⟩
        refine ⟨(e κ x).symm ⟨z, hz⟩, h.trans_le (le_of_eq ?_)⟩
        change _ = (((richStepMid (ctx κ x) (r κ x) c s).revCenters.map (pe (e κ x))).filter _).card
        rw [mid_centers, Finset.filter_map, Finset.card_map]
        refine congrArg Finset.card ?_
        ext w
        simp only [Finset.mem_filter, Function.comp_apply, e_pe_val, Equiv.apply_symm_apply]
        exact Iff.rfl
      · rintro ⟨j, h⟩
        refine ⟨(e κ x j).1, (e κ x j).2, h.trans_le (le_of_eq ?_)⟩
        change (((richStepMid (ctx κ x) (r κ x) c s).revCenters.map (pe (e κ x))).filter _).card = _
        rw [mid_centers, Finset.filter_map, Finset.card_map]
        refine congrArg Finset.card ?_
        ext w
        simp only [Finset.mem_filter, Function.comp_apply, e_pe_val]
        exact Iff.rfl
  refine (loc_TC _).cases ((hc.late.prodMk (stable_spatial hc hm.revC)).prodMk ((stable_fail hc hm (.of_forall hw)).prodMk
    ((hm.read.prodMk hm.queue).map fun p => popC p.1 p.2))) fun v C1 h1 hv => ?_
  obtain ⟨⟨v1, v2⟩, v3, v4⟩ := v
  by_cases g1 : v1 = true ∧ v2 = true
  · refine TC.congr (c := fun κ x => { pullSt (e κ x) (midO (ctx κ x) (r κ x) s) with status := .spatialFail })
      { hm.mono h1 with status := stableOn_const _ } fun κ hκ => ?_
    filter_upwards [hv κ hκ, hr' κ (h1 hκ)] with x q1 q2
    rw [q2, ite_eq_left]
    · rfl
    · simp only [Prod.mk.injEq] at q1
      exact ⟨of_decide_eq_true (q1.1.1.trans g1.1), of_decide_eq_true (q1.1.2.trans g1.2)⟩
  replace hr' : ∀ κ ∈ C1, ∀ᶠ x in l κ, r' κ x = if richStepNumFailCond (ctx κ x) (midO (ctx κ x) (r κ x) s) then { midO (ctx κ x) (r κ x) s with status := .numFail }
      else match popUnreadQueue (ctx κ x) (midO (ctx κ x) (r κ x) s).readSet (midO (ctx κ x) (r κ x) s).queue with
        | some ((y, d), q) => { midO (ctx κ x) (r κ x) s with status := .active, isExtra := true, nextPivot := some y, queue := (y, d) :: q }
        | none => advanceLevels (ctx κ x) (a κ x) ((ctx κ x).J_max - (midO (ctx κ x) (r κ x) s).level)
            { midO (ctx κ x) (r κ x) s with status := .active, queue := [], blockRevs := ∅ } := fun κ hκ => by
    filter_upwards [hv κ hκ, hr' κ (h1 hκ)] with x q1 q2
    rw [q2, ite_eq_right]
    simp only [Prod.mk.injEq] at q1
    exact fun g => g1 ⟨q1.1.1.symm.trans (decide_eq_true g.1), q1.1.2.symm.trans (decide_eq_true g.2)⟩
  by_cases g3 : v3 = true
  · refine TC.congr (c := fun κ x => { pullSt (e κ x) (midO (ctx κ x) (r κ x) s) with status := .numFail })
      { hm.mono h1 with status := stableOn_const _ } fun κ hκ => ?_
    filter_upwards [hv κ hκ, hr' κ hκ] with x q1 q2
    simp only [Prod.mk.injEq] at q1
    rw [q2, ite_eq_left (of_decide_eq_true (q1.2.1.trans g3))]; rfl
  replace hr' : ∀ κ ∈ C1, ∀ᶠ x in l κ, r' κ x = match popUnreadQueue (ctx κ x) (midO (ctx κ x) (r κ x) s).readSet (midO (ctx κ x) (r κ x) s).queue with
        | some ((y, d), q) => { midO (ctx κ x) (r κ x) s with status := .active, isExtra := true, nextPivot := some y, queue := (y, d) :: q }
        | none => advanceLevels (ctx κ x) (a κ x) ((ctx κ x).J_max - (midO (ctx κ x) (r κ x) s).level)
            { midO (ctx κ x) (r κ x) s with status := .active, queue := [], blockRevs := ∅ } := fun κ hκ => by
    filter_upwards [hv κ hκ, hr' κ hκ] with x q1 q2
    simp only [Prod.mk.injEq] at q1
    rw [q2, ite_eq_right fun g => g3 (q1.2.1.symm.trans (decide_eq_true g))]
  have hpop : ∀ κ ∈ C1, ∀ᶠ x in l κ, (popUnreadQueue (ctx κ x) (midO (ctx κ x) (r κ x) s).readSet (midO (ctx κ x) (r κ x) s).queue).map
      (Prod.map (Prod.map (pe (e κ x)) id) (List.map (Prod.map (pe (e κ x)) id))) = v4 := fun κ hκ => (hv κ hκ).mono fun x q1 => by
    simp only [Prod.mk.injEq] at q1
    rw [← pop_pullSt]; exact q1.2.2
  cases v4 with
  | some w =>
    obtain ⟨⟨j, d⟩, q⟩ := w
    refine TC.congr (c := fun κ x => { pullSt (e κ x) (midO (ctx κ x) (r κ x) s) with status := .active, extra := true, piv := some j, queue := (j, d) :: q })
      { hm.mono h1 with status := stableOn_const _, extra := stableOn_const _, piv := stableOn_const _, queue := stableOn_const _ } fun κ hκ => ?_
    filter_upwards [hpop κ hκ, hr' κ hκ] with x q1 q2
    obtain ⟨⟨⟨y, d'⟩, q'⟩, q3, q4⟩ := Option.map_eq_some_iff.1 q1
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at q4
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := q4
    rw [q2, q3]; rfl
  | none =>
    refine (loc_TC _).cases ((hc.J.mono h1).prodMk (hm.level.mono h1)) fun w C2 h2 hw2 => ?_
    have s2 := h2.trans h1
    refine TC.congr (tc_advance (w.1 - w.2) (hc.mono s2) (a := a) (fun j => (ha j).mono s2)
      (r := fun κ x => { midO (ctx κ x) (r κ x) s with status := .active, queue := [], blockRevs := ∅ }) ?_
      (.of_forall fun κ hκ => (hw κ (s2 hκ)).mono fun x q => q.congr rfl rfl rfl rfl)) fun κ hκ => ?_
    · exact TC.congr (c := fun κ x => { pullSt (e κ x) (midO (ctx κ x) (r κ x) s) with status := .active, queue := [] })
        { hm.mono s2 with status := stableOn_const _, queue := stableOn_const _ } fun κ _ => Eventually.of_forall fun x => rfl
    · filter_upwards [hpop κ (h2 hκ), hr' κ (h2 hκ), hw2 κ hκ] with x q1 q2 q3
      rw [q2, Option.map_eq_none_iff.1 q1, ← q3]; rfl

end

end Anderson3D.PrefixLim
