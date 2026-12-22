import Anderson3D.PrefixLimState

/-!
# Scores, pivots and ridge points near the limit

* `tame_score` : the scores of a tame state at convergent parameters converge.
* `stable_high` : the first unread site with a high score is stable.
* `stable_ridge` : the ridge point is stable as a discrete object `ridgeC` : the number of the grid point and the site; `ridge_pullSt` :
  the parameters are functions of it. The grid in `β` is infinite; there the scores rise to their value at `β = 0`, also in the limit.
-/

namespace Anderson3D.PrefixLim

open Filter Topology Set Matrix
open scoped ComplexOrder
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.PrefixTree Anderson3D.HeatExec Anderson3D.AdaptiveHeat
open Anderson3D.HeatScores Anderson3D.HeatDynamics
open AndersonTools AndersonTools.Traces AndersonTools.Freedman

noncomputable section

variable {n : Type*}

/-! ## Search -/

section Search

variable {S S' : Type*}

open Classical in
/-- Result of the ridge search as a discrete object. -/
def ridgeC (g₁ g₂ : ℕ → Option S) : Option ((ℕ ⊕ ℕ) × S) :=
  if h : ∃ k, (g₁ k).isSome then (g₁ (Nat.find h)).map fun x => (Sum.inl (Nat.find h), x)
  else if h : ∃ k, (g₂ k).isSome then (g₂ (Nat.find h)).map fun x => (Sum.inr (Nat.find h), x)
  else none

/-- Parameters of a grid point. -/
def ridgePt (β τ τn : ℝ) : ℕ ⊕ ℕ → ℝ × ℝ
  | .inl k => ((19 / 20 : ℝ) ^ k * β, τ)
  | .inr j => (0, max ((19 / 20 : ℝ) ^ j * τ) τn)

lemma ridge_code (g : ℝ → ℝ → Option S) (β τ τn : ℝ) : ridgeOf g β τ τn =
    (ridgeC (fun k => g ((19 / 20 : ℝ) ^ k * β) τ) fun j => g 0 (max ((19 / 20 : ℝ) ^ j * τ) τn)).map fun p =>
      ((ridgePt β τ τn p.1).1, (ridgePt β τ τn p.1).2, p.2) := by
  classical
  unfold ridgeOf ridgeC
  by_cases h1 : ∃ k : ℕ, (g ((19 / 20 : ℝ) ^ k * β) τ).isSome
  · rw [dite_eq_left h1, dite_eq_left h1, Option.map_map]; rfl
  · rw [dite_eq_right h1, dite_eq_right h1]
    by_cases h2 : ∃ j : ℕ, (g 0 (max ((19 / 20 : ℝ) ^ j * τ) τn)).isSome
    · rw [dite_eq_left h2, dite_eq_left h2, Option.map_map]; rfl
    · rw [dite_eq_right h2, dite_eq_right h2]; rfl

lemma ridgeC_map (f : S → S') (g₁ g₂ : ℕ → Option S) :
    ridgeC (fun k => (g₁ k).map f) (fun k => (g₂ k).map f) = (ridgeC g₁ g₂).map (Prod.map id f) := by
  classical
  unfold ridgeC
  simp only [Option.isSome_map]
  by_cases h1 : ∃ k, (g₁ k).isSome
  · rw [dite_eq_left h1, dite_eq_left h1, Option.map_map, Option.map_map]; rfl
  · rw [dite_eq_right h1, dite_eq_right h1]
    by_cases h2 : ∃ k, (g₂ k).isSome
    · rw [dite_eq_left h2, dite_eq_left h2, Option.map_map, Option.map_map]; rfl
    · rw [dite_eq_right h2, dite_eq_right h2]; rfl

/-- The first site of a list outside `R` with a property. -/
def firstC [DecidableEq S] (ord : List S) (R : Finset S) (p : S → Bool) : Option S := ord.find? fun i => decide (i ∉ R) && p i

end Search

section Family

variable [Fintype n] [DecidableEq n] {X : Type*} {l : ℝ → Filter X} {C C' : Set ℝ} {L : ℝ → X → ℕ} [∀ κ x, NeZero (L κ x)]
  {ctx : ∀ κ x, HeatExecCtx (L κ x)} {e : ∀ κ x, n ≃ {z // z ∈ (ctx κ x).D.inp.Q}} {a₀ b₀ : ℝ}
  {r : ∀ κ x, RichHeatState (ctx κ x)}

omit [Fintype n] in
/-- The pivot search in the chart. -/
lemma high_chart {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} (e : n ≃ {z // z ∈ ctx.D.inp.Q}) (r : RichHeatState ctx) (β τ : ℝ) :
    (highAt ctx r β τ).map (pe e) = firstC (ctx.extCoordList.map (pe e)) (pullSt e r).read fun i =>
      decide (2 * ctx.l / ctx.D.inp.κ.val ≤ ctx.safeRowScore r.T_ext r.yCur r.G_full β (r.rho0 * τ) (e i)) := by
  classical
  unfold highAt firstC
  rw [List.find?_map]
  congr 1
  refine congrArg (fun p => List.find? p ctx.extCoordList) (funext fun x => ?_)
  simp only [Function.comp_apply, e_pe]
  have h : pe e x ∈ (pullSt e r).read ↔ x ∈ r.readSet := Finset.mem_map' (pe e)
  simp only [h, Bool.decide_and, decide_not]

variable [∀ κ, NeBot (l κ)]

/-- Hypotheses on parameters: convergent, `β ≥ 0`, `τ` bounded below. -/
structure ParOK (l : ℝ → Filter X) (C : Set ℝ) (β τ : ℝ → X → ℝ) : Prop where
  b : TameOn l C β
  t : TameOn l C τ
  b0 : CE C fun κ => ∀ᶠ x in l κ, 0 ≤ β κ x
  t0 : CE C fun κ => ∃ a > 0, ∀ᶠ x in l κ, a ≤ τ κ x

omit [∀ κ, NeBot (l κ)] in
lemma ParOK.mono {β τ : ℝ → X → ℝ} (h : ParOK l C β τ) (hC : C' ⊆ C) : ParOK l C' β τ :=
  ⟨h.b.mono hC, h.t.mono hC, h.b0.mono hC, h.t0.mono hC⟩

omit [Fintype n] [DecidableEq n] [∀ κ, NeBot (l κ)] in
lemma TC.rho {c : ℝ → X → CS n} (h : TC l C c) : TameOn l C fun κ x => (c κ x).rho :=
  (h.cell.map fun p => p.2.2.1).tame

omit [Fintype n] [DecidableEq n] [∀ κ, NeBot (l κ)] in
lemma TC.par {c : ℝ → X → CS n} (h : TC l C c) : ParOK l C (fun κ x => (c κ x).beta) fun κ x => (c κ x).tau :=
  ⟨h.beta, h.tau, h.bnn, h.tpos⟩

/-- **Scores converge.** -/
theorem tame_score (hc : TCtx l C ctx e a₀ b₀) (h : TC l C fun κ x => pullSt (e κ x) (r κ x))
    (hw : CE C fun κ => ∀ᶠ x in l κ, Wk (r κ x)) {β τ : ℝ → X → ℝ} (hp : ParOK l C β τ) :
    TameOn l C fun κ x (i : n) => (ctx κ x).safeRowScore (r κ x).T_ext (r κ x).yCur (r κ x).G_full (β κ x)
      ((r κ x).rho0 * τ κ x) (e κ x i) := by
  refine score_data hc h hw (loc_tame _) fun C1 h1 mR mB h2 h3 => ?_
  refine (loc_tame _).ce (hp.b0.mono h1) fun C2 h4 b0 => (loc_tame _).ce (hp.t0.mono (h4.trans h1)) fun C3 h5 t0 =>
    (loc_tame _).ce (h.rpos.mono (h5.trans (h4.trans h1))) fun C4 h6 r0 => ?_
  have s := h6.trans (h5.trans (h4.trans h1))
  refine ((((h.y.mono s).prodMk (h.G.mono s)).prodMk ((hp.b.mono s).prodMk ((h.rho.mono s).map₂ (hp.t.mono s) continuous_mul))).map
    (g := fun p => scoreC mR mB p.1.1 p.1.2 p.2.1 p.2.2) fun κ hκ z hz => ?_).congr fun κ hκ => ?_
  · obtain ⟨y, G, hy, hG, hu, hd⟩ := h3 κ (h4 (h5 (h6 hκ)))
    obtain ⟨a, ha, ha'⟩ := t0 κ (h6 hκ)
    obtain ⟨a', ha0, ha''⟩ := r0 κ hκ
    have e1 : z.1.1 = y := tendsto_nhds_unique ((continuous_fst.fst.tendsto z).comp hz) hy
    have e2 : z.1.2 = G := tendsto_nhds_unique ((continuous_fst.snd.tendsto z).comp hz) hG
    have e3 : 0 ≤ z.2.1 := ge_of_tendsto ((continuous_snd.fst.tendsto z).comp hz) (b0 κ (h5 (h6 hκ)))
    have e4 : a' * a ≤ z.2.2 := ge_of_tendsto ((continuous_snd.snd.tendsto z).comp hz) (by
      filter_upwards [ha', ha''] with x q1 q2
      exact mul_le_mul q2 q1 ha.le (ha0.le.trans q2))
    exact continuousAt_scoreC mR mB (by rw [e2]; exact hu) (by rw [e1]; exact hd) e3 ((mul_pos ha0 ha).trans_le e4)
  · obtain ⟨a, ha, ha'⟩ := t0 κ (h6 hκ)
    obtain ⟨a', ha0, ha''⟩ := r0 κ hκ
    filter_upwards [h2 κ (h4 (h5 (h6 hκ))), b0 κ (h5 (h6 hκ)), ha', ha''] with x q1 q2 q3 q4
    exact funext fun i => (q1.1 _ _ q2 (mul_pos (ha0.trans_le q4) (ha.trans_le q3)) i).symm

omit [Fintype n] [DecidableEq n] in
/-- `l` stays away from `0`. -/
lemma TCtx.l_low {ctx : ∀ κ x, HeatExecCtx (L κ x)} {e : ∀ κ x, n ≃ {z // z ∈ (ctx κ x).D.inp.Q}} (hc : TCtx l C ctx e a₀ b₀)
    {κ : ℝ} (hκ : κ ∈ C) (c : ℝ) (h0 : 0 < c) : ¬ Tendsto (fun x => c * (ctx κ x).l) (l κ) (𝓝 0) := by
  obtain ⟨a, ha, h1⟩ := hc.pow_low (1 + ePar) hκ
  exact not_zero_of_low (mul_pos h0 ha) (h1.mono fun x hx => mul_le_mul_of_nonneg_left hx h0.le)

omit [Fintype n] [DecidableEq n] in
lemma TCtx.l_tame {ctx : ∀ κ x, HeatExecCtx (L κ x)} {e : ∀ κ x, n ≃ {z // z ∈ (ctx κ x).D.inp.Q}} (hc : TCtx l C ctx e a₀ b₀)
    (c : ℝ) : TameOn l C fun κ x => c * (ctx κ x).l := (hc.pow (1 + ePar)).map_continuous (continuous_const.mul continuous_id)

/-- Threshold test in the form of the run. -/
lemma thr_iff {κ a s : ℝ} (h : 0 < κ) : a / κ ≤ s ↔ a ≤ κ * s := by rw [div_le_iff₀ h, mul_comm]

/-- **High scores are stable tests.** -/
theorem stable_thr (hc : TCtx l C ctx e a₀ b₀) (h : TC l C fun κ x => pullSt (e κ x) (r κ x))
    (hw : CE C fun κ => ∀ᶠ x in l κ, Wk (r κ x)) {β τ : ℝ → X → ℝ} (hp : ParOK l C β τ) :
    StableOn l C fun κ x (i : n) => decide (2 * (ctx κ x).l / (ctx κ x).D.inp.κ.val ≤
      (ctx κ x).safeRowScore (r κ x).T_ext (r κ x).yCur (r κ x).G_full (β κ x) ((r κ x).rho0 * τ κ x) (e κ x i)) := by
  refine (StableOn.pi fun i => stableOn_le (hc.l_tame 2) ((tame_score hc h hw hp).map_continuous (continuous_apply i))
    fun κ hκ h0 => hc.l_low hκ 2 two_pos h0.1).congr fun κ hκ => (hc.fac κ hκ).mono fun x hx => ?_
  funext i
  rw [hx]
  exact decide_eq_decide.2 (thr_iff (hc.sub hκ)).symm

/-- **The pivot is stable.** -/
theorem stable_high (hc : TCtx l C ctx e a₀ b₀) (h : TC l C fun κ x => pullSt (e κ x) (r κ x))
    (hw : CE C fun κ => ∀ᶠ x in l κ, Wk (r κ x)) {β τ : ℝ → X → ℝ} (hp : ParOK l C β τ) :
    StableOn l C fun κ x => (highAt (ctx κ x) (r κ x) (β κ x) (τ κ x)).map (pe (e κ x)) :=
  (((hc.ord.prodMk h.read).prodMk (stable_thr hc h hw hp)).map fun p => firstC p.1.1 p.1.2 p.2).congr fun κ _ =>
    Eventually.of_forall fun x => (high_chart (e κ x) (r κ x) (β κ x) (τ κ x)).symm

/-- The table of the first search: the grid in `β`. -/
theorem stable_grid (hc : TCtx l C ctx e a₀ b₀) (h : TC l C fun κ x => pullSt (e κ x) (r κ x))
    (hw : CE C fun κ => ∀ᶠ x in l κ, Wk (r κ x)) {β τ : ℝ → X → ℝ} (hp : ParOK l C β τ) :
    StableOn l C fun κ x (i : n) (k : ℕ) => decide (2 * (ctx κ x).l / (ctx κ x).D.inp.κ.val ≤
      (ctx κ x).safeRowScore (r κ x).T_ext (r κ x).yCur (r κ x).G_full ((19 / 20 : ℝ) ^ k * β κ x) ((r κ x).rho0 * τ κ x)
        (e κ x i)) := by
  classical
  refine score_data hc h hw (loc_stable _) fun C1 h1 mR mB h2 h3 => ?_
  refine (loc_stable _).ce (hp.b0.mono h1) fun C2 h4 b0 => (loc_stable _).ce (hp.t0.mono (h4.trans h1)) fun C3 h5 t0 =>
    (loc_stable _).ce (h.rpos.mono (h5.trans (h4.trans h1))) fun C4 h6 r0 =>
    (loc_stable _).ce ((ce_tendsto hp.b).mono (h6.trans (h5.trans (h4.trans h1)))) fun C5 h7 bl =>
    (loc_stable _).ce ((ce_tendsto (h.rho.map₂ hp.t continuous_mul)).mono (h7.trans (h6.trans (h5.trans (h4.trans h1))))) fun C6 h8 al => ?_
  have s4 := h8.trans (h7.trans (h6.trans h5))
  have s := s4.trans (h4.trans h1)
  have hk0 : ∀ k : ℕ, (0 : ℝ) ≤ (19 / 20 : ℝ) ^ k := fun k => by positivity
  have hpk : ∀ k : ℕ, ParOK l C6 (fun κ x => (19 / 20 : ℝ) ^ k * β κ x) τ := fun k =>
    ⟨(hp.b.mono s).map_continuous (continuous_const.mul continuous_id), hp.t.mono s,
      (hp.b0.mono s).imp fun κ _ h => h.mono fun x hx => mul_nonneg (hk0 k) hx, hp.t0.mono s⟩
  have hp0 : ParOK l C6 (fun _ _ => (0 : ℝ)) τ :=
    ⟨.const 0, hp.t.mono s, .of_forall fun κ _ => Eventually.of_forall fun _ => le_rfl, hp.t0.mono s⟩
  have hw' := hw.mono s
  refine StableOn.pi fun i => ?_
  have h9 := StableOn.leastD_mono (C := C6) (l := l) (u := fun κ x => 2 * (ctx κ x).l)
    (v := fun k κ x => (ctx κ x).safeRowScore (r κ x).T_ext (r κ x).yCur (r κ x).G_full ((19 / 20 : ℝ) ^ k * β κ x)
      ((r κ x).rho0 * τ κ x) (e κ x i))
    (w := fun κ x => (ctx κ x).safeRowScore (r κ x).T_ext (r κ x).yCur (r κ x).G_full 0 ((r κ x).rho0 * τ κ x) (e κ x i))
    (s.trans hc.sub) ((hc.mono s).l_tame 2)
    (fun k => (tame_score (hc.mono s) (h.mono s) hw' (hpk k)).map_continuous (continuous_apply i))
    ((tame_score (hc.mono s) (h.mono s) hw' hp0).map_continuous (continuous_apply i))
    (fun κ hκ => (hc.mono s).l_low hκ 2 two_pos) (fun κ hκ => ?_) fun κ hκ a b ha hb => ?_
  · refine ((h9.map fun p k => p.1 && decide (p.2 ≤ k)).congr fun κ hκ => ?_)
    obtain ⟨a, ha, ha'⟩ := t0 κ (h6 (h7 (h8 hκ)))
    obtain ⟨a', ha0, ha''⟩ := r0 κ (h7 (h8 hκ))
    filter_upwards [h2 κ (h4 (s4 hκ)), b0 κ (s4 hκ), ha', ha'', hc.fac κ (s hκ)] with x q1 q2 q3 q4 q5
    have hα : 0 < (r κ x).rho0 * τ κ x := mul_pos (ha0.trans_le q4) (ha.trans_le q3)
    have hκ0 : 0 < κ := hc.sub (s hκ)
    funext k
    simp only [q5, thr_iff hκ0]
    have hmono : ∀ j k : ℕ, j ≤ k → 2 * (ctx κ x).l ≤ κ * (ctx κ x).safeRowScore (r κ x).T_ext (r κ x).yCur (r κ x).G_full
        ((19 / 20 : ℝ) ^ j * β κ x) ((r κ x).rho0 * τ κ x) (e κ x i) → 2 * (ctx κ x).l ≤ κ * (ctx κ x).safeRowScore
        (r κ x).T_ext (r κ x).yCur (r κ x).G_full ((19 / 20 : ℝ) ^ k * β κ x) ((r κ x).rho0 * τ κ x) (e κ x i) := fun j k hjk hj => by
      refine hj.trans (mul_le_mul_of_nonneg_left ?_ hκ0.le)
      rw [q1.1 _ _ (mul_nonneg (hk0 _) q2) hα, q1.1 _ _ (mul_nonneg (hk0 _) q2) hα]
      exact scoreC_mono mR q1.2.1 q1.2.2 (mul_nonneg (hk0 _) q2)
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk) q2) hα le_rfl i
    by_cases hex : ∃ k, 2 * (ctx κ x).l ≤ κ * (ctx κ x).safeRowScore (r κ x).T_ext (r κ x).yCur (r κ x).G_full
        ((19 / 20 : ℝ) ^ k * β κ x) ((r κ x).rho0 * τ κ x) (e κ x i)
    · have hex' : ∃ k, decide (2 * (ctx κ x).l ≤ κ * (ctx κ x).safeRowScore (r κ x).T_ext (r κ x).yCur (r κ x).G_full
          ((19 / 20 : ℝ) ^ k * β κ x) ((r κ x).rho0 * τ κ x) (e κ x i)) = true := hex.imp fun k h => decide_eq_true h
      unfold PrefixTree.leastD
      rw [dite_eq_left hex', decide_eq_true hex, Bool.true_and]
      refine decide_eq_decide.2 ⟨fun h => hmono _ _ h (of_decide_eq_true (Nat.find_spec hex')), fun h =>
        Nat.find_min' hex' (decide_eq_true h)⟩
    · rw [decide_eq_false hex, Bool.false_and]
      exact (decide_eq_false fun h => hex ⟨k, h⟩).symm
  · obtain ⟨a, ha, ha'⟩ := t0 κ (h6 (h7 (h8 hκ)))
    obtain ⟨a', ha0, ha''⟩ := r0 κ (h7 (h8 hκ))
    filter_upwards [h2 κ (h4 (s4 hκ)), b0 κ (s4 hκ), ha', ha''] with x q1 q2 q3 q4 k
    have hα : 0 < (r κ x).rho0 * τ κ x := mul_pos (ha0.trans_le q4) (ha.trans_le q3)
    rw [q1.1 _ _ (mul_nonneg (hk0 _) q2) hα, q1.1 _ _ le_rfl hα]
    exact scoreC_mono mR q1.2.1 q1.2.2 le_rfl (mul_nonneg (hk0 _) q2) hα le_rfl i
  · obtain ⟨y, G, hy, hG, hu, hd⟩ := h3 κ (h4 (s4 hκ))
    obtain ⟨β₁, hβ⟩ := bl κ (h8 hκ)
    obtain ⟨α₁, hα₁⟩ := al κ hκ
    obtain ⟨t₁, ht₁, ht⟩ := t0 κ (h6 (h7 (h8 hκ)))
    obtain ⟨r₁, hr₁, hr⟩ := r0 κ (h7 (h8 hκ))
    have hβ0 : 0 ≤ β₁ := ge_of_tendsto hβ (b0 κ (s4 hκ))
    have hα0 : 0 < α₁ := (mul_pos hr₁ ht₁).trans_le (ge_of_tendsto hα₁ (by
      filter_upwards [ht, hr] with x q1 q2
      exact mul_le_mul q2 q1 ht₁.le (hr₁.le.trans q2)))
    have lim : ∀ (bf : X → ℝ) (b₁ : ℝ), Tendsto bf (l κ) (𝓝 b₁) → (∀ᶠ x in l κ, 0 ≤ bf x) → 0 ≤ b₁ →
        Tendsto (fun x => (ctx κ x).safeRowScore (r κ x).T_ext (r κ x).yCur (r κ x).G_full (bf x) ((r κ x).rho0 * τ κ x) (e κ x i))
          (l κ) (𝓝 (scoreC mR mB y G b₁ α₁ i)) := fun bf b₁ hb hb0 h0 => by
      have q := ((continuousAt_pi.1 (continuousAt_scoreC mR mB hu hd h0 hα0) i).tendsto).comp
        ((hy.prodMk_nhds hG).prodMk_nhds (hb.prodMk_nhds hα₁))
      refine q.congr' ?_
      filter_upwards [h2 κ (h4 (s4 hκ)), hb0, ht, hr] with x q1 q2 q3 q4
      exact (q1.1 _ _ q2 (mul_pos (hr₁.trans_le q4) (ht₁.trans_le q3)) i).symm
    have ha1 : ∀ k, a k = scoreC mR mB y G ((19 / 20 : ℝ) ^ k * β₁) α₁ i := fun k => tendsto_nhds_unique (ha k)
      (lim _ _ (hβ.const_mul _) ((b0 κ (s4 hκ)).mono fun x hx => mul_nonneg (hk0 k) hx) (mul_nonneg (hk0 k) hβ0))
    have hb1 : b = scoreC mR mB y G 0 α₁ i := tendsto_nhds_unique hb
      (lim _ 0 tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl) le_rfl)
    rw [hb1, show a = fun k => scoreC mR mB y G ((19 / 20 : ℝ) ^ k * β₁) α₁ i from funext ha1]
    have q : Tendsto (fun p : ((n → ℂ) × Matrix n n ℂ) × (ℝ × ℝ) => scoreC mR mB p.1.1 p.1.2 p.2.1 p.2.2 i)
        (𝓝 ((y, G), ((0 : ℝ), α₁))) (𝓝 (scoreC mR mB y G 0 α₁ i)) :=
      (continuousAt_pi.1 (continuousAt_scoreC mR mB hu hd le_rfl hα0) i).tendsto
    have q2 : Tendsto (fun k : ℕ => ((y, G), ((19 / 20 : ℝ) ^ k * β₁, α₁))) atTop (𝓝 ((y, G), ((0 : ℝ), α₁))) := by
      refine tendsto_const_nhds.prodMk_nhds (Tendsto.prodMk_nhds ?_ tendsto_const_nhds)
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (19 / 20 : ℝ)) (by norm_num) (by norm_num)).mul_const β₁
      rwa [zero_mul] at this
    exact Tendsto.comp (f := fun k : ℕ => ((y, G), ((19 / 20 : ℝ) ^ k * β₁, α₁)))
      (g := fun p : ((n → ℂ) × Matrix n n ℂ) × (ℝ × ℝ) => scoreC mR mB p.1.1 p.1.2 p.2.1 p.2.2 i) q q2

/-- **The ridge point is stable** as a discrete object. -/
theorem stable_ridge (hc : TCtx l C ctx e a₀ b₀) (h : TC l C fun κ x => pullSt (e κ x) (r κ x))
    (hw : CE C fun κ => ∀ᶠ x in l κ, Wk (r κ x)) {τn : ℝ → X → ℝ} (hn : TameOn l C τn)
    (hn0 : CE C fun κ => ∃ a > 0, ∀ᶠ x in l κ, a ≤ τn κ x) :
    StableOn l C fun κ x => ridgeC
      (fun k => (highAt (ctx κ x) (r κ x) ((19 / 20 : ℝ) ^ k * (r κ x).beta) (r κ x).tau).map (pe (e κ x)))
      (fun j => (highAt (ctx κ x) (r κ x) 0 (max ((19 / 20 : ℝ) ^ j * (r κ x).tau) (τn κ x))).map (pe (e κ x))) := by
  have hp : ParOK l C (fun κ x => (r κ x).beta) fun κ x => (r κ x).tau := h.par
  have g1 := ((hc.ord.prodMk h.read).prodMk (stable_grid hc h hw hp)).map fun p k => firstC p.1.1 p.1.2 fun i => p.2 i k
  have hj : ∀ j : ℕ, ParOK l C (fun _ _ => (0 : ℝ)) fun κ x => max ((19 / 20 : ℝ) ^ j * (r κ x).tau) (τn κ x) := fun j =>
    ⟨.const 0, h.tau.map₂ hn (g := fun a b => max ((19 / 20 : ℝ) ^ j * a) b)
        ((continuous_const.mul continuous_fst).max continuous_snd),
      .of_forall fun κ _ => Eventually.of_forall fun _ => le_rfl,
      hn0.imp fun κ _ ⟨a, h0, h1⟩ => ⟨a, h0, h1.mono fun x hx => hx.trans (le_max_right _ _)⟩⟩
  have g2 := stable_seq (fun j => stable_high hc h hw (hj j)) (by
    obtain ⟨B1, hB1, k1⟩ := ce_tendsto h.tau
    obtain ⟨B2, hB2, k2⟩ := hn0
    refine ⟨B1 ∪ B2, hB1.union hB2, fun κ hκ hn => ?_⟩
    obtain ⟨t₁, ht⟩ := k1 κ hκ fun h => hn (Or.inl h)
    obtain ⟨a, ha, ha'⟩ := k2 κ hκ fun h => hn (Or.inr h)
    have q : Tendsto (fun k : ℕ => (19 / 20 : ℝ) ^ k * (|t₁| + 1)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (19 / 20 : ℝ)) (by norm_num) (by norm_num)).mul_const (|t₁| + 1)
      rwa [zero_mul] at this
    obtain ⟨J, hJ⟩ := (q.eventually_lt_const ha).exists_forall_of_atTop
    refine ⟨J, ?_⟩
    filter_upwards [ht.eventually_lt_const (lt_of_le_of_lt (le_abs_self t₁) (lt_add_one _)), ha'] with x q1 q2 j hj
    have q3 : ∀ j ≥ J, max ((19 / 20 : ℝ) ^ j * (r κ x).tau) (τn κ x) = τn κ x := fun j hj =>
      max_eq_right ((mul_le_mul_of_nonneg_left (le_of_lt q1) (by positivity)).trans ((hJ j hj).le.trans q2))
    simp only [q3 j hj, q3 J le_rfl])
  refine ((g1.prodMk g2).map fun p => ridgeC p.1 p.2).congr fun κ _ => Eventually.of_forall fun x => ?_
  simp only [high_chart]

omit [Fintype n] [DecidableEq n] in
/-- The ridge point of the run from its discrete object. -/
lemma ridge_pullSt {L : ℕ} [NeZero L] {ctx : HeatExecCtx L} (e : n ≃ {z // z ∈ ctx.D.inp.Q}) (r : RichHeatState ctx) (τn : ℝ) :
    (ridgePick ctx r τn).map (fun q => (q.1, q.2.1, pe e q.2.2)) = (ridgeC
      (fun k => (highAt ctx r ((19 / 20 : ℝ) ^ k * r.beta) r.tau).map (pe e))
      (fun j => (highAt ctx r 0 (max ((19 / 20 : ℝ) ^ j * r.tau) τn)).map (pe e))).map fun p =>
        ((ridgePt r.beta r.tau τn p.1).1, (ridgePt r.beta r.tau τn p.1).2, p.2) := by
  rw [ridgeC_map]
  unfold ridgePick
  rw [ridge_code, Option.map_map, Option.map_map]
  rfl

end Family

end

end Anderson3D.PrefixLim
