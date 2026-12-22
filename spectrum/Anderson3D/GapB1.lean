import Anderson3D.HeatProcessExec4

/-!
# Part B, section 1: Concrete Heat Execution Contexts, One-History Failure Bound, Count Padding

1. `HeatConsts`: the uniform constant tuple `(c_D, C_in, C_met, A_bound, B0)` of a heat trial.
2. `exists_heatCtx_and_fail_thresh`: uniform `(lam_star, t_star)` such that every `HeatEntryData`
   matching the constants with `lam ≤ lam_star`, `t ≤ t_star`, `t_f < lam²` extends to a
   `HeatExec.HeatExecCtx` (all propositional fields discharged by `exists_heatExec_thresh`,
   `AdaptiveHeat.heat_exterior_contact_location` and
   `AdaptiveHeat.heat_tree_schedule_and_address_count`), and every such context has
   `Pr(concreteTotalNumFail) ≤ exp(-t^{-heatFailExp})` (`HeatExec.concrete_heat_fail_prob_le`).
3. `heat_cyl_fail_le`: the one-history estimate — on any past cylinder of
   `Multiscale.fullProductSpace` fixing the stage-`j` reports on the exterior coordinates,
   `Pr(C ∩ {heat trial fails}) ≤ exp(-t^{-heatFailExp}) · Pr(C)`
   (via `HeatExec.fullProductSpace_heat_suffix_law`).
4. `pad_cylinder_count`: converts a cylinder count bound `≤ N ω` into the exact count `= N ω`
   required by `stageReplayDAG_simultaneous_numFail_bound`, by adding empty-failure dummy cylinders.
-/

namespace Anderson3D.GapB

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open Anderson3D.AdaptiveHeat
open Anderson3D.HeatScores
open Anderson3D.HeatDynamics
open Anderson3D.HeatExec
open Anderson3D.ResetGeom
open Anderson3D.Multiscale
open AndersonTools
open AndersonTools.Freedman
open AndersonTools.Replay

noncomputable section

/-! ## 1. Uniform heat-trial constants -/

/-- Uniform constant tuple of the local heat trial. -/
structure HeatConsts where
  c_D : ℝ
  C_in : ℝ
  C_met : ℝ
  A_bound : ℝ
  B0 : ℕ
  hcD : 0 < c_D
  hCD : c_D ≤ C_in
  hCin : 1 ≤ C_in
  hCmet : 0 ≤ C_met
  hA : 1 ≤ A_bound

/-- A heat entry datum uses the constant tuple `K`. -/
def HeatConsts.Matches (K : HeatConsts) {L : ℕ} [NeZero L] (D : HeatEntryData L) : Prop :=
  D.c_D = K.c_D ∧ D.C_in = K.C_in ∧ D.C_met = K.C_met ∧ D.inp.A_bound = K.A_bound ∧ D.inp.B0 = K.B0

/-! ## 2. Context construction and master failure bound -/

/-- **Uniform thresholds for concrete heat execution.** -/
theorem exists_heatCtx_and_fail_thresh (K : HeatConsts) :
    ∃ lam_star t_star : ℝ, 0 < lam_star ∧ 0 < t_star ∧
      (∀ {L : ℕ} [NeZero L] (D : HeatEntryData L), K.Matches D →
        D.inp.lam ≤ lam_star → D.inp.t ≤ t_star → D.inp.t_f < D.inp.lam ^ 2 →
        ∃ ctx : HeatExecCtx L, ctx.D = D) ∧
      (∀ {L : ℕ} [NeZero L] (ctx : HeatExecCtx L), K.Matches ctx.D → ctx.D.inp.t ≤ t_star →
        prodMeasure ctx.P_ext (concreteTotalNumFail ctx) ≤
          ENNReal.ofReal (Real.exp (-ctx.D.inp.t ^ (-heatFailExp)))) := by
  obtain ⟨lam1, t1, hl1, ht1, _, hok⟩ := exists_heatExec_thresh K.B0 K.hcD K.hCin K.hCmet K.hA
  obtain ⟨t_loc, htl, _, hloc⟩ :=
    heat_exterior_contact_location K.B0 K.hcD K.hCD K.hCin K.hCmet
  obtain ⟨_, t_tree, _, htt, _, htree⟩ := heat_tree_schedule_and_address_count K.hCin
  obtain ⟨_, _, t_fail, _, _, htf, _, _, hfail⟩ :=
    concrete_heat_fail_prob_le K.B0 K.hcD K.hCD K.hCin K.hCmet K.hA
  refine ⟨lam1, min t1 (min t_loc (min t_tree t_fail)), hl1,
    lt_min ht1 (lt_min htl (lt_min htt htf)), ?_, ?_⟩
  · intro L _ D hK hlam ht htf_lt
    obtain ⟨h1, h2, h3, h4, h5⟩ := hK
    have ht_1 : D.inp.t ≤ t1 := ht.trans (min_le_left _ _)
    have ht_loc : D.inp.t ≤ t_loc := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
    have ht_tree : D.inp.t ≤ t_tree :=
      ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hok' := hok D.inp.lam D.inp.t D.hlam_pos hlam D.inp.ht_pos ht_1
    have hlocD := (hloc D h1 h2 h3 h5 ht_loc).1
    refine ⟨{ D := D
              ht_ok := by rw [h1, h2, h3, h4, h5]; exact hok'
              hpos := htf_lt
              hloc_score := ?_
              htau_Jmax := (htree D.inp.t D.inp.ht_pos ht_tree).1 }, rfl⟩
    intro T_ext hT hTc y E G β α hβ hα hy hdamp hG1 hG2 hM i hscore
    have heq : (D.inp.A0 \ T_ext) \ D.inp.B = D.inp.A0 \ (D.inp.B ∪ T_ext) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    have key := hlocD T_ext hT hTc y E G hβ hα
    simp only [] at key
    rw [heq] at key
    exact key hy (fun x hx => h1 ▸ h2 ▸ hdamp x hx) hG1 hG2 hM i hscore
  · intro L _ ctx hK ht
    obtain ⟨h1, h2, h3, h4, h5⟩ := hK
    have ht_f : ctx.D.inp.t ≤ t_fail :=
      ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact (hfail ctx ht_f h1 h2 h3 h4 h5).2.2

/-- Uniform `λ` threshold for concrete heat execution. -/
def HeatConsts.lamStar (K : HeatConsts) : ℝ := Classical.choose (exists_heatCtx_and_fail_thresh K)

/-- Uniform clock threshold for concrete heat execution. -/
def HeatConsts.tStar (K : HeatConsts) : ℝ :=
  Classical.choose (Classical.choose_spec (exists_heatCtx_and_fail_thresh K))

lemma HeatConsts.spec (K : HeatConsts) :
    0 < K.lamStar ∧ 0 < K.tStar ∧
      (∀ {L : ℕ} [NeZero L] (D : HeatEntryData L), K.Matches D →
        D.inp.lam ≤ K.lamStar → D.inp.t ≤ K.tStar → D.inp.t_f < D.inp.lam ^ 2 →
        ∃ ctx : HeatExecCtx L, ctx.D = D) ∧
      (∀ {L : ℕ} [NeZero L] (ctx : HeatExecCtx L), K.Matches ctx.D → ctx.D.inp.t ≤ K.tStar →
        prodMeasure ctx.P_ext (concreteTotalNumFail ctx) ≤
          ENNReal.ofReal (Real.exp (-ctx.D.inp.t ^ (-heatFailExp)))) :=
  Classical.choose_spec (Classical.choose_spec (exists_heatCtx_and_fail_thresh K))

lemma HeatConsts.lamStar_pos (K : HeatConsts) : 0 < K.lamStar := K.spec.1
lemma HeatConsts.tStar_pos (K : HeatConsts) : 0 < K.tStar := K.spec.2.1

/-- **Concrete heat execution context** built from a heat entry datum
under the uniform thresholds; it carries exactly `D` (`mkHeatExecCtx_D`). -/
def mkHeatExecCtx (K : HeatConsts) {L : ℕ} [NeZero L] (D : HeatEntryData L) (hK : K.Matches D)
    (hlam : D.inp.lam ≤ K.lamStar) (ht : D.inp.t ≤ K.tStar) (hpos : D.inp.t_f < D.inp.lam ^ 2) :
    HeatExecCtx L :=
  Classical.choose (K.spec.2.2.1 D hK hlam ht hpos)

@[simp] lemma mkHeatExecCtx_D (K : HeatConsts) {L : ℕ} [NeZero L] (D : HeatEntryData L)
    (hK : K.Matches D) (hlam : D.inp.lam ≤ K.lamStar) (ht : D.inp.t ≤ K.tStar)
    (hpos : D.inp.t_f < D.inp.lam ^ 2) :
    (mkHeatExecCtx K D hK hlam ht hpos).D = D :=
  Classical.choose_spec (K.spec.2.2.1 D hK hlam ht hpos)

open Classical in
/-- Real-valued form of the master failure bound. -/
lemma heat_fail_eventProb_le (K : HeatConsts) {L : ℕ} [NeZero L] (ctx : HeatExecCtx L)
    (hK : K.Matches ctx.D) (ht : ctx.D.inp.t ≤ K.tStar) :
    ctx.P_ext.eventProb
        (Finset.univ.filter fun e => e ∈ concreteTotalNumFail ctx) ≤
      Real.exp (-ctx.D.inp.t ^ (-heatFailExp)) := by
  classical
  have h := K.spec.2.2.2 ctx hK ht
  have hset : ((Finset.univ.filter fun e => e ∈ concreteTotalNumFail ctx :
      Finset ({x // x ∈ ctx.D.extCoords} → Bool)) : Set _) = concreteTotalNumFail ctx := by
    ext e; simp
  rw [← hset, prodMeasure_apply_finset] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h

/-! ## 3. One-history conditional failure bound on `fullProductSpace` -/

/-- The heat-trial failure event of `ctx`, read through the true signs of a full sample. -/
def heatTrialFailOmega {L m : ℕ} [NeZero L] {PrivCoord : Type} {PrivVal : PrivCoord → Type}
    (ctx : HeatExecCtx L) (ω : FullOmega L m PrivCoord PrivVal) : Prop :=
  (fun x : {w // w ∈ ctx.D.extCoords} => fullOmegaTrueSign ω x.1) ∈ concreteTotalNumFail ctx

open Classical in
/-- **One-history estimate**: on any past cylinder `C`
(independent of the exterior flips from stage `j` on) on which the stage-`j` reports of the exterior
coordinates equal the stored `b_ext`, the heat trial fails with conditional probability at most
`exp(-t^{-heatFailExp})`. -/
theorem heat_cyl_fail_le (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    (K : HeatConsts) (ctx : HeatExecCtx H.L) (hK : K.Matches ctx.D) (ht : ctx.D.inp.t ≤ K.tStar)
    (hlam_eq : ctx.D.inp.lam = H.lam) (htf_eq : ctx.D.inp.t_f = H.clock H.m)
    {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ H.m)
    (C : Finset (FullOmega H.L H.m PrivCoord PrivVal))
    (hC_past : ResetGeom.dependsOnlyOn (Finset.univ \ futureFlipCoords ctx.D.extCoords j) C)
    (hC_rep : ∀ ω ∈ C, ∀ x ∈ ctx.D.extCoords,
      StageState.stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω x) (fun i => ω (.inr (.inl (x, i)))) j =
        ctx.D.inp.b_ext x) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb
        (C.filter fun ω => heatTrialFailOmega ctx ω) ≤
      Real.exp (-ctx.D.inp.t ^ (-heatFailExp)) *
        (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb C := by
  classical
  let F : Finset ({x // x ∈ ctx.D.extCoords} → Bool) :=
    Finset.univ.filter fun e => e ∈ concreteTotalNumFail ctx
  have hlaw := fullProductSpace_heat_suffix_law P H PrivCoord PrivVal P_priv ctx.D ctx.ht1 ctx.hpos
    hlam_eq htf_eq hj1 hjm C hC_past hC_rep F
  simp only at hlaw
  have hfilter : (C.filter fun ω => heatTrialFailOmega ctx ω) =
      C.filter fun ω => (fun x : {w // w ∈ ctx.D.extCoords} => fullOmegaTrueSign ω x.1) ∈ F := by
    refine Finset.filter_congr fun ω _ => ?_
    simp [F, heatTrialFailOmega]
  rw [hfilter, hlaw]
  have hF := heat_fail_eventProb_le K ctx hK ht
  exact mul_le_mul_of_nonneg_right hF (Replay.FiniteProductSpace.eventProb_nonneg _ _)

/-! ## 4. Padding a cylinder count bound to the exact count -/

/-- **Count padding**: a family of cylinders whose per-sample multiplicity is at most `N ω` can be
completed by dummy cylinders with empty failure sets so that the multiplicity is exactly `N ω`. -/
theorem pad_cylinder_count {Coord : Type*} [Fintype Coord] [DecidableEq Coord]
    {Val : Coord → Type*} [∀ i, Fintype (Val i)] [∀ i, DecidableEq (Val i)]
    (P_sp : Replay.FiniteProductSpace Coord Val)
    {α : Type} [Fintype α] (A : Finset α) (C Fail : α → Finset ((i : Coord) → Val i))
    (N : ((i : Coord) → Val i) → ℕ) {ε : ℝ} (hε : 0 ≤ ε) (TotalFail : Finset ((i : Coord) → Val i))
    (hcount : ∀ ω, (A.filter fun a => ω ∈ C a).card ≤ N ω)
    (hfail : ∀ a ∈ A, P_sp.eventProb (Fail a) ≤ ε * P_sp.eventProb (C a))
    (hcover : TotalFail ⊆ A.biUnion Fail) :
    ∃ (β : Type) (_ : Fintype β) (A' : Finset β) (C' Fail' : β → Finset ((i : Coord) → Val i)),
      (∀ ω, (A'.filter fun b => ω ∈ C' b).card = N ω) ∧
      (∀ b ∈ A', P_sp.eventProb (Fail' b) ≤ ε * P_sp.eventProb (C' b)) ∧
      TotalFail ⊆ A'.biUnion Fail' := by
  classical
  let M : ℕ := Finset.univ.sup N
  let cnt : ((i : Coord) → Val i) → ℕ := fun ω => (A.filter fun a => ω ∈ C a).card
  let C' : α ⊕ Fin M → Finset ((i : Coord) → Val i)
    | .inl a => C a
    | .inr k => Finset.univ.filter fun ω => cnt ω + k.val < N ω
  let Fail' : α ⊕ Fin M → Finset ((i : Coord) → Val i)
    | .inl a => Fail a
    | .inr _ => ∅
  let A' : Finset (α ⊕ Fin M) := A.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr
  refine ⟨α ⊕ Fin M, inferInstance, A', C', Fail', fun ω => ?_, fun b hb => ?_, ?_⟩
  · have hdisj : Disjoint ((A.map Function.Embedding.inl).filter fun b => ω ∈ C' b)
        (((Finset.univ : Finset (Fin M)).map Function.Embedding.inr).filter fun b => ω ∈ C' b) := by
      refine Finset.disjoint_left.mpr fun b hb1 hb2 => ?_
      rcases Finset.mem_map.mp (Finset.mem_filter.mp hb1).1 with ⟨a, _, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_filter.mp hb2).1 with ⟨k, _, hk⟩
      cases hk
    have h1 : ((A.map Function.Embedding.inl).filter fun b => ω ∈ C' b).card = cnt ω := by
      rw [Finset.filter_map, Finset.card_map]; rfl
    have h2 : (((Finset.univ : Finset (Fin M)).map Function.Embedding.inr).filter
        fun b => ω ∈ C' b).card = N ω - cnt ω := by
      rw [Finset.filter_map, Finset.card_map]
      have hset : ((Finset.univ : Finset (Fin M)).filter ((fun b => ω ∈ C' b) ∘ ⇑Function.Embedding.inr)) =
          Finset.univ.filter fun k : Fin M => k.val < N ω - cnt ω := by
        refine Finset.filter_congr fun k _ => ?_
        simp only [Function.comp, C', Function.Embedding.inr_apply, Finset.mem_filter, Finset.mem_univ,
          true_and]
        omega
      rw [hset]
      have hNM : N ω ≤ M := Finset.le_sup (f := N) (Finset.mem_univ ω)
      have hc : (Finset.univ.filter fun k : Fin M => k.val < N ω - cnt ω).card = N ω - cnt ω := by
        rw [Fin.card_filter_val_lt]; omega
      exact hc
    rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj, h1, h2]
    have := hcount ω
    change cnt ω ≤ N ω at this
    omega
  · rcases Finset.mem_union.mp hb with hb | hb
    · rcases Finset.mem_map.mp hb with ⟨a, ha, rfl⟩
      exact hfail a ha
    · rcases Finset.mem_map.mp hb with ⟨k, _, rfl⟩
      change P_sp.eventProb ∅ ≤ ε * P_sp.eventProb _
      rw [show P_sp.eventProb ∅ = 0 by simp [Replay.FiniteProductSpace.eventProb]]
      exact mul_nonneg hε (Replay.FiniteProductSpace.eventProb_nonneg _ _)
  · intro ω hω
    rcases Finset.mem_biUnion.mp (hcover hω) with ⟨a, ha, hωa⟩
    exact Finset.mem_biUnion.mpr ⟨.inl a, Finset.mem_union_left _ (Finset.mem_map_of_mem _ ha), hωa⟩

end

end Anderson3D.GapB
