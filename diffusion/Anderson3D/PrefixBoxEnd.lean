import Anderson3D.PrefixLimTab
import Anderson3D.GapBIn9

/-!
# The test at the end of a branch near the limit

* `extC` : the exterior change of the inverse in the chart, `ext_chart` : it is `extChange` at the energy of the state.
* `tame_ext` : it converges, for states with `Wk`.
* `stable_accept` : the test `Accept` at the end of a branch is stable. Only completed states matter, and these have `Wk`.
* `stable_group` : the sites read by the branch, with the component, are stable in the chart.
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

/-! ## The exterior change -/

/-- Exterior change in the chart: `mA`, `mB` active sites and core, `S` sites read, `G`, `G₀` the two inverses. -/
def extC (mA mB : n → Bool) (S : Finset n) (G G₀ : Matrix n n ℂ) : Matrix n n ℂ := Matrix.of fun i j =>
  if (mA i && !mB i && decide (i ∉ S)) && (mA j && !mB j && decide (j ∉ S)) then G i j - G₀ i j else 0

omit [Fintype n] in
lemma continuous_extC (mA mB : n → Bool) (S : Finset n) :
    Continuous fun p : Matrix n n ℂ × Matrix n n ℂ => extC mA mB S p.1 p.2 := by
  refine continuous_matrix fun i j => ?_
  unfold extC
  simp only [Matrix.of_apply]
  split_ifs
  · exact (continuous_fst.matrix_elem i j).sub (continuous_snd.matrix_elem i j)
  · exact continuous_const

section One

variable {L : ℕ} [NeZero L] {ctx : HeatExecCtx L}

lemma ext_chart (e : n ≃ {z // z ∈ ctx.D.inp.Q}) {r : RichHeatState ctx} (hw : Wk r) (i j : n) :
    extChange r r.E_cur (e i).1 (e j).1 = extC (tabC e ctx.D.inp.A0) (tabC e ctx.D.inp.B) (pullSt e r).read (pullSt e r).G
      (Mc e ctx.D.inp.y0 - (r.E_cur : ℂ) • 1)⁻¹ i j := by
  classical
  have hs : ∀ i, (e i).1 ∈ survivors r ↔
      (tabC e ctx.D.inp.A0 i && !tabC e ctx.D.inp.B i && decide (i ∉ (pullSt e r).read)) = true := fun i => by
    have h0 := mem_read_pullSt e (r := r) (i := i)
    unfold survivors tabC
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, h0, and_assoc]
  have hG : preInv r r.E_cur = r.G_full := Matrix.inv_eq_right_inv hw.inv
  have hG0 : entryInv ctx r.E_cur (e i) (e j) = (Mc e ctx.D.inp.y0 - (r.E_cur : ℂ) • 1)⁻¹ i j := by
    rw [← Mc_energy, Matrix.inv_submatrix_equiv]; rfl
  unfold extChange extC
  rw [Matrix.of_apply]
  by_cases h : (e i).1 ∈ survivors r ∧ (e j).1 ∈ survivors r
  · rw [dite_eq_left h, ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨(hs i).1 h.1, (hs j).1 h.2⟩), hG, ← hG0]; rfl
  · rw [dite_eq_right h, ite_eq_right (by rw [Bool.and_eq_true]; exact fun q => h ⟨(hs i).2 q.1, (hs j).2 q.2⟩)]

omit [DecidableEq n] in
/-- Sums over the active sites in the chart. -/
lemma sum_A0 (e : n ≃ {z // z ∈ ctx.D.inp.Q}) (f : Torus3D L → ℝ) :
    ∑ i ∈ ctx.D.inp.A0, f i = ∑ i, if tabC e ctx.D.inp.A0 i = true then f (e i).1 else 0 := by
  classical
  have h1 : ∑ i, (if tabC e ctx.D.inp.A0 i = true then f (e i).1 else 0) =
      ∑ z : {z // z ∈ ctx.D.inp.Q}, if z.1 ∈ ctx.D.inp.A0 then f z.1 else 0 := by
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun i _ => if_congr (by simp [tabC]) rfl rfl
  rw [h1, Finset.sum_coe_sort ctx.D.inp.Q fun z => if z ∈ ctx.D.inp.A0 then f z else 0, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 ctx.D.inp.hA0_sub_Q]

omit [Fintype n] [DecidableEq n] in
lemma all_A0 (e : n ≃ {z // z ∈ ctx.D.inp.Q}) {p : Torus3D L → Prop} :
    (∀ i ∈ ctx.D.inp.A0, p i) ↔ ∀ i, tabC e ctx.D.inp.A0 i = true → p (e i).1 := by
  refine ⟨fun h i hi => h _ (of_decide_eq_true hi), fun h i hi => ?_⟩
  have := h (e.symm ⟨i, ctx.D.inp.hA0_sub_Q hi⟩)
  rw [Equiv.apply_symm_apply] at this
  exact this (decide_eq_true (by rw [Equiv.apply_symm_apply]; exact hi))

end One

section Lim

variable [∀ κ, NeBot (l κ)]

/-- **The exterior change converges.** -/
theorem tame_ext (hc : TCtx l C ctx e a₀ b₀) (h : TC l C fun κ x => pullSt (e κ x) (r κ x))
    (hw : ∀ κ ∈ C, ∀ᶠ x in l κ, Wk (r κ x)) :
    TameOn l C fun κ x => Matrix.of fun i j => extChange (r κ x) (r κ x).E_cur (e κ x i).1 (e κ x j).1 := by
  refine (loc_tame _).cases hc.A fun mA C1 h1 hA => (loc_tame _).cases (hc.B.mono h1) fun mB C2 h2 hB =>
    (loc_tame _).cases (h.read.mono (h2.trans h1)) fun S C3 h3 hS => ?_
  have s := h3.trans (h2.trans h1)
  have hE : TameOn l C fun κ x => (r κ x).E_cur :=
    h.cell.tame.map_continuous (g := fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2) (by fun_prop)
  have hb := boxM_entry hc
  refine (loc_tame _).ce (hb.b.mono s) fun C4 h4 hb4 => ?_
  have hG0 := tame_box_inv (hb.t.mono (h4.trans s)) hb4 (hE.mono (h4.trans s))
  refine (((h.G.mono (h4.trans s)).prodMk hG0).map_continuous (continuous_extC mA mB S)).congr fun κ hκ => ?_
  filter_upwards [hw κ (s (h4 hκ)), hA κ (h2 (h3 (h4 hκ))), hB κ (h3 (h4 hκ)), hS κ (h4 hκ)] with x q1 q2 q3 q4
  ext i j
  rw [Matrix.of_apply, ext_chart (e κ x) q1, q2, q3, q4]

/-- **The five bounds are stable.** -/
theorem stable_ext (hc : TCtx l C ctx e a₀ b₀) (h : TC l C fun κ x => pullSt (e κ x) (r κ x))
    (hw : ∀ κ ∈ C, ∀ᶠ x in l κ, Wk (r κ x)) {K : ℝ → X → ℝ} (hK : TameOn l C K)
    (hK0 : CE C fun κ => ∃ a > 0, ∀ᶠ x in l κ, a ≤ K κ x) :
    StableOn l C fun κ x => open Classical in decide (ExtTest (r κ x) (K κ x)) := by
  classical
  refine (loc_stable _).cases hc.A fun mA C1 h1 hA => (loc_stable _).ce (hK0.mono h1) fun C2 h2 hK0 => ?_
  have s := h2.trans h1
  have hY := (tame_ext hc h hw).mono s
  have hc' := hc.mono s
  have hK := hK.mono s
  have ht := hc'.t
  set Y : ℝ → X → Matrix n n ℂ := fun κ x => Matrix.of fun i j => extChange (r κ x) (r κ x).E_cur (e κ x i).1 (e κ x j).1 with hYd
  have hlow : ∀ p : ℝ, ∀ κ ∈ C2, ∃ a > 0, ∀ᶠ x in l κ, a ≤ K κ x * (ctx κ x).D.inp.t ^ p := fun p κ hκ => by
    obtain ⟨a, ha, h3⟩ := hK0 κ hκ
    obtain ⟨b, hb, h4⟩ := hc'.pow_low p hκ
    exact ⟨a * b, mul_pos ha hb, by filter_upwards [h3, h4] with x q1 q2; exact mul_le_mul q1 q2 hb.le (ha.le.trans q1)⟩
  have test : ∀ (p : ℝ) {v : ℝ → X → ℝ}, TameOn l C2 v →
      StableOn l C2 fun κ x => decide (κ * v κ x ≤ K κ x * (ctx κ x).D.inp.t ^ p) := fun p v hv =>
    stableOn_ge (hK.map₂ (hc'.pow p) continuous_mul) hv fun κ hκ q =>
      let ⟨_, h0, h3⟩ := hlow p κ hκ; not_zero_of_low h0 h3 q.1
  have nrm : ∀ i j : n, Continuous fun Z : Matrix n n ℂ => ‖Z i j‖ := fun i j => (continuous_id.matrix_elem i j).norm
  have sp : ∀ i j : n, StableOn l C2 fun κ x => decide (κ * ((1 + (torusL1Dist (L κ x) (e κ x i).1 (e κ x j).1 : ℝ)) ^ betaPar *
      ‖Y κ x i j‖) ≤ K κ x * (ctx κ x).D.inp.t ^ (sPar / 2)) := fun i j => by
    have hg : Continuous fun p : ℕ × ℝ => (1 + (p.1 : ℝ)) ^ betaPar * p.2 :=
      continuous_prod_of_discrete_left.2 fun d => (continuous_const.mul continuous_id : Continuous fun z : ℝ => (1 + (d : ℝ)) ^ betaPar * z)
    exact test _ (((hc'.dist i j).tame.prodMk (hY.map_continuous (nrm i j))).map_continuous hg)
  have l2 : ∀ i : n, StableOn l C2 fun κ x => decide (κ * Real.sqrt ((ctx κ x).D.inp.t * ∑ j, if mA j = true then ‖Y κ x i j‖ ^ 2 else 0) ≤
      K κ x * (ctx κ x).D.inp.t ^ (sPar / 2)) := fun i => by
    refine test _ ((ht.prodMk hY).map_continuous
      (g := fun p : ℝ × Matrix n n ℂ => Real.sqrt (p.1 * ∑ j, if mA j = true then ‖p.2 i j‖ ^ 2 else 0)) ?_)
    refine (continuous_fst.mul (continuous_finsetSum _ fun j _ => ?_)).sqrt
    split_ifs
    · exact ((nrm i j).comp continuous_snd).pow 2
    · exact continuous_const
  have l4 : ∀ i : n, StableOn l C2 fun κ x => decide (κ * Real.sqrt (Real.sqrt ((ctx κ x).D.inp.t ^ 2 *
      ∑ j, if mA j = true then ‖Y κ x i j‖ ^ 4 else 0)) ≤ K κ x * (ctx κ x).D.inp.t ^ (sPar / 2 + (1 + deltaPar) / 4)) := fun i => by
    refine test _ ((ht.prodMk hY).map_continuous
      (g := fun p : ℝ × Matrix n n ℂ => Real.sqrt (Real.sqrt (p.1 ^ 2 * ∑ j, if mA j = true then ‖p.2 i j‖ ^ 4 else 0))) ?_)
    refine ((continuous_fst.pow 2).mul (continuous_finsetSum _ fun j _ => ?_)).sqrt.sqrt
    split_ifs
    · exact ((nrm i j).comp continuous_snd).pow 4
    · exact continuous_const
  have hs : StableOn l C2 fun κ x => decide (κ * ((ctx κ x).D.inp.t * ∑ i, if mA i = true then
      ∑ j, (if mA j = true then ‖Y κ x i j‖ ^ 2 else 0) else 0) ≤ K κ x * (ctx κ x).D.inp.t ^ (-(1 + (1 / 2 : ℝ) * deltaPar))) := by
    refine test _ ((ht.prodMk hY).map_continuous (g := fun p : ℝ × Matrix n n ℂ => p.1 * ∑ i, if mA i = true then
      ∑ j, (if mA j = true then ‖p.2 i j‖ ^ 2 else 0) else 0) ?_)
    refine continuous_fst.mul (continuous_finsetSum _ fun i _ => ?_)
    split_ifs
    · refine continuous_finsetSum _ fun j _ => ?_
      split_ifs
      · exact ((nrm i j).comp continuous_snd).pow 2
      · exact continuous_const
    · exact continuous_const
  have dg : StableOn l C2 fun κ x => decide (κ * (∑ i, if mA i = true then
      max (‖Y κ x i i‖ - 5 / 4 * K κ x * (ctx κ x).D.inp.t ^ ((31 / 100 : ℝ) * deltaPar)) 0 ^ 2 else 0) ≤
      K κ x * (ctx κ x).D.inp.t ^ (-(1 : ℝ) + (58 / 100 : ℝ) * deltaPar)) := by
    refine test _ (((hK.prodMk (hc'.pow ((31 / 100 : ℝ) * deltaPar))).prodMk hY).map_continuous
      (g := fun p : (ℝ × ℝ) × Matrix n n ℂ => ∑ i, if mA i = true then max (‖p.2 i i‖ - 5 / 4 * p.1.1 * p.1.2) 0 ^ 2 else 0) ?_)
    refine continuous_finsetSum _ fun i _ => ?_
    split_ifs
    · exact ((((nrm i i).comp continuous_snd).sub ((continuous_const.mul (continuous_fst.comp continuous_fst)).mul
        (continuous_snd.comp continuous_fst))).max continuous_const).pow 2
    · exact continuous_const
  refine (((StableOn.pi fun i => StableOn.pi fun j => sp i j).prodMk ((StableOn.pi l2).prodMk ((StableOn.pi l4).prodMk
    (hs.prodMk dg)))).map fun p => decide ((∀ i, mA i = true → ∀ j, mA j = true → p.1 i j = true) ∧ (∀ i, mA i = true → p.2.1 i = true) ∧
      (∀ i, mA i = true → p.2.2.1 i = true) ∧ p.2.2.2.1 = true ∧ p.2.2.2.2 = true)).congr fun κ hκ => ?_
  filter_upwards [hc'.fac κ hκ, hA κ (h2 hκ)] with x q1 q2
  have hp : K κ x * (ctx κ x).D.inp.t ^ (sPar / 2 + (1 + deltaPar) / 4) =
      K κ x * (ctx κ x).D.inp.t ^ (sPar / 2) * (ctx κ x).D.inp.t ^ ((1 + deltaPar) / 4) := by
    rw [Real.rpow_add (ctx κ x).D.inp.ht_pos, mul_assoc]
  refine decide_eq_decide.2 ?_
  simp only [decide_eq_true_eq, hp, hYd, Matrix.of_apply]
  constructor
  · rintro ⟨g1, g2, g3, g4, g5⟩
    refine ⟨(all_A0 (e κ x)).2 fun i hi => (all_A0 (e κ x)).2 fun j hj => ?_, (all_A0 (e κ x)).2 fun i hi => ?_,
      (all_A0 (e κ x)).2 fun i hi => ?_, ?_, ?_⟩
    · rw [q1]; exact g1 i (q2 ▸ hi) j (q2 ▸ hj)
    · rw [q1, sum_A0 (e κ x), q2]; exact g2 i (q2 ▸ hi)
    · rw [q1, sum_A0 (e κ x), q2]; exact g3 i (q2 ▸ hi)
    · simp only [q1, sum_A0 (e κ x), q2]; exact g4
    · rw [q1, sum_A0 (e κ x), q2]; exact g5
  · rintro ⟨g1, g2, g3, g4, g5⟩
    rw [q1] at g4 g5
    simp only [q1] at g1 g2 g3
    refine ⟨fun i hi j hj => (all_A0 (e κ x)).1 ((all_A0 (e κ x)).1 g1 i (q2 ▸ hi)) j (q2 ▸ hj), fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
    · have := (all_A0 (e κ x)).1 g2 i (q2 ▸ hi); rwa [sum_A0 (e κ x), q2] at this
    · have := (all_A0 (e κ x)).1 g3 i (q2 ▸ hi); rwa [sum_A0 (e κ x), q2] at this
    · simpa only [sum_A0 (e κ x), q2] using g4
    · rwa [sum_A0 (e κ x), q2] at g5

/-- **The test at the end of a branch is stable.** -/
theorem stable_accept (hc : TCtx l C ctx e a₀ b₀) (h : TC l C fun κ x => pullSt (e κ x) (r κ x))
    (hw : CE C fun κ => ∀ᶠ x in l κ, (r κ x).status ≠ .deadBranch → Wk (r κ x))
    {K : ℝ → X → ℝ} (hK : TameOn l C K) (hK0 : CE C fun κ => ∃ a > 0, ∀ᶠ x in l κ, a ≤ K κ x) :
    StableOn l C fun κ x => open Classical in decide (Accept (K κ x) (r κ x)) := by
  classical
  refine (loc_stable _).cases h.status fun st C1 h1 hst => (loc_stable _).ce (hw.mono h1) fun C2 h2 hw => ?_
  have s := h2.trans h1
  by_cases h0 : st = .completed
  swap
  · refine (stableOn_const false).congr fun κ hκ => (hst κ (h2 hκ)).mono fun x q => ?_
    exact (decide_eq_false fun g => h0 (q.symm.trans g.done)).symm
  have hw' : ∀ κ ∈ C2, ∀ᶠ x in l κ, Wk (r κ x) := fun κ hκ => by
    filter_upwards [hw κ hκ, hst κ (h2 hκ)] with x q1 q2
    exact q1 fun g => by rw [show (r κ x).status = st from q2, h0] at g; exact absurd g (by decide)
  have hcard : StableOn l C2 fun κ x => decide (((r κ x).T_ext.card : ℝ) < (ctx κ x).D.inp.t ^ (-(1 + ehPar))) := by
    refine (loc_stable _).cases ((h.read.mono s).map Finset.card) fun m C3 h3 hm =>
      ((hc.sT m).mono (h3.trans s)).congr fun κ hκ => (hm κ hκ).mono fun x q => ?_
    have h4 : (pullSt (e κ x) (r κ x)).read.card = (r κ x).T_ext.card := by
      change ((r κ x).readSet.map (pe (e κ x))).card = ((r κ x).readSet.image Subtype.val).card
      rw [Finset.card_map, Finset.card_image_of_injective _ Subtype.val_injective]
    rw [← h4, q]
  refine ((hcard.prodMk (stable_ext (hc.mono s) (h.mono s) hw' (hK.mono s) (hK0.mono s))).map fun p => p.1 && p.2).congr
    fun κ hκ => (hst κ (h2 hκ)).mono fun x q => ?_
  rw [← Bool.decide_and]
  exact decide_eq_decide.2 ⟨fun g => ⟨q.trans h0, g.1, g.2⟩, fun g => ⟨g.card, g.bounds⟩⟩

omit [Fintype n] [∀ κ, NeBot (l κ)] in
/-- **The group of a branch is stable in the chart.** -/
theorem stable_group (hc : TCtx l C ctx e a₀ b₀) (h : TC l C fun κ x => pullSt (e κ x) (r κ x)) :
    StableOn l C fun κ x => tabC (e κ x) (group (r κ x)) := by
  classical
  refine ((hc.B.prodMk h.read).map fun p i => p.1 i || decide (i ∈ p.2)).congr fun κ _ => Eventually.of_forall fun x => funext fun i => ?_
  have h0 := mem_read_pullSt (e κ x) (r := r κ x) (i := i)
  simp only [tabC, group, h0, Finset.mem_union, Bool.decide_or]

end Lim

end

end Anderson3D.PrefixLim
