import Anderson3D.GapB1

/-!
# Part B, section 2: `HeatProcessExecContract` from the Heat-Trial Input Map

* `SwDagProps sw C_heat` — the two properties of Part A's `sw.dagCuts` / `sw.dagBound` that the
  contract repeats (`hdag_step` at all nodes, `hdagBound_heat` at clearing-anchor nodes). They are
  statements about Part A's objects only and are proved in the modules on Part A.
* `HeatTrialInputs … sw K` — the heat-trial input map of the replay argument:
  for each clearing stage `s + 1` and
  anchor `y`, the finite set `inputs s y ω` of concrete heat execution contexts presented by the run
  along the sample `ω` (one per input cell). Its fields are exactly the replay facts:
  occurrence of a given input is a past cylinder (it does not read the exterior flips from stage
  `s + 1` on), fixes the exterior stage-`(s+1)` reports to the stored `b_ext`, is local to
  `B₁(y, t_{s+1}^{-11})`, and the number of inputs along `ω` is at most the number of predecessor
  cells of the `clearingAnchor s y` DAG node.
* `heatNumFail I s y` — the event that some heat-trial input at `(s, y)` along `ω` fails
  numerically (`HeatExec.concreteTotalNumFail` read through the true signs).
* `heatContract` — the `ReplayDAG.HeatProcessExecContract` with `c_heat_fail = 1`,
  `γ_heat_fail = heatFailExp` (absolute constants) under `H.clock 0 ≤ K.tStar`.
-/

namespace Anderson3D.GapB

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open Anderson3D.AdaptiveHeat
open Anderson3D.HeatDynamics
open Anderson3D.HeatExec
open Anderson3D.ResetGeom
open Anderson3D.Multiscale
open AndersonTools
open AndersonTools.Freedman
open AndersonTools.Replay

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
    {privSite : PrivCoord → Torus3D H.L}

/-- The two DAG cut-count properties of Part A's `sw` repeated in `HeatProcessExecContract`. -/
structure SwDagProps (sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite)
    (C_heat_cut : ℝ) : Prop where
  hC_nn : 0 ≤ C_heat_cut
  hstep : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (v : ReplayNode H.L P.Nc H.m),
    Replay.cellCount (sw.dagCuts ω v) ≤
      sw.dagBound v * Replay.cellCount
        (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds v).biUnion (sw.dagCuts ω))
  hheat : ∀ v : ReplayNode H.L P.Nc H.m, v.isClearingLayer = true →
    Real.log (sw.dagBound v : ℝ) ≤ C_heat_cut * (1 + H.zClock v.stageIdx) ^ 2

/-- Heat-trial locality ball `B₁(y, t_{s+1}^{-11})`. -/
def heatBall (H : HorizonConfig P) (s : Fin H.m) (y : Torus3D H.L) : Finset (Torus3D H.L) :=
  Finset.univ.filter fun u : Torus3D H.L =>
    (ResetGeom.torusL1Dist H.L y u : ℝ) ≤ (H.clock (s.val + 1)) ^ (-11 : ℝ)

open Classical in
/-- **Heat-trial input map**: the concrete heat execution contexts presented at
clearing anchor `y` of stage `s + 1` along each sample, with the replay-cylinder properties. -/
structure HeatTrialInputs (P : ScaleParams) (H : HorizonConfig P)
    (PrivCoord : Type) [Fintype PrivCoord] [DecidableEq PrivCoord]
    (PrivVal : PrivCoord → Type) [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (P_priv : Replay.FiniteProductSpace PrivCoord PrivVal)
    (privSite : PrivCoord → Torus3D H.L)
    (sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite) (K : HeatConsts) where
  /-- Heat-trial inputs (one per input cell) at `(s, y)` along `ω`. -/
  inputs : Fin H.m → Torus3D H.L → FullOmega H.L H.m PrivCoord PrivVal → Finset (HeatExecCtx H.L)
  /-- Uniform constants and the stage-`(s+1)` clock / horizon parameters. -/
  consts : ∀ s y ω, ∀ ctx ∈ inputs s y ω,
    K.Matches ctx.D ∧ ctx.D.inp.t = H.clock (s.val + 1) ∧ ctx.D.inp.lam = H.lam ∧
      ctx.D.inp.t_f = H.clock H.m
  /-- Number of inputs along `ω` is at most the number of predecessor cells of `clearingAnchor s y`. -/
  count : ∀ (s : Fin H.m) (y : Torus3D H.L), s.val + 1 ≤ H.J_clear → ∀ ω,
    (inputs s y ω).card ≤ Replay.cellCount
      (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds (.clearingAnchor s y)).biUnion
        (sw.dagCuts ω))
  /-- Occurrence of an input is a past cylinder: it does not read the exterior flips from `s + 1` on. -/
  past : ∀ (s : Fin H.m) (y : Torus3D H.L) (ctx : HeatExecCtx H.L),
    ResetGeom.dependsOnlyOn (Finset.univ \ futureFlipCoords ctx.D.extCoords (s.val + 1))
      (Finset.univ.filter fun ω => ctx ∈ inputs s y ω)
  /-- Along an occurrence, the exterior stage-`(s+1)` reports are the stored `b_ext`. -/
  rep : ∀ s y ω, ∀ ctx ∈ inputs s y ω, ∀ x ∈ ctx.D.extCoords,
    StageState.stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω x) (fun i => ω (.inr (.inl (x, i))))
      (s.val + 1) = ctx.D.inp.b_ext x
  /-- Occurrence of an input is local to `B₁(y, t_{s+1}^{-11})`. -/
  local_occ : ∀ (s : Fin H.m) (y : Torus3D H.L) (ctx : HeatExecCtx H.L),
    ResetGeom.dependsOnlyOn (fullSpatialSupport (m := H.m) privSite (heatBall H s y))
      (Finset.univ.filter fun ω => ctx ∈ inputs s y ω)
  /-- Exterior coordinates of every input lie in `B₁(y, t_{s+1}^{-11})`. -/
  local_ext : ∀ s y ω, ∀ ctx ∈ inputs s y ω, ctx.D.extCoords ⊆ heatBall H s y

namespace HeatTrialInputs

variable {sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite} {K : HeatConsts}

open Classical in
/-- Heat numerical failure event at clearing stage `s + 1`, anchor `y`: some heat-trial input along
`ω` fails numerically. Empty past the clearing cutoff. -/
def heatNumFail (I : HeatTrialInputs P H PrivCoord PrivVal P_priv privSite sw K)
    (s : Fin H.m) (y : Torus3D H.L) : Finset (FullOmega H.L H.m PrivCoord PrivVal) :=
  Finset.univ.filter fun ω => s.val + 1 ≤ H.J_clear ∧ ∃ ctx ∈ I.inputs s y ω, heatTrialFailOmega ctx ω

/-- Off `heatNumFail s y` (at a clearing stage), every heat-trial input at `(s, y)` along `ω`
runs without numerical failure: the hand-off used by the commit step (Part C). -/
lemma not_trialFail_of_not_mem_heatNumFail
    (I : HeatTrialInputs P H PrivCoord PrivVal P_priv privSite sw K)
    {s : Fin H.m} {y : Torus3D H.L} (hJ : s.val + 1 ≤ H.J_clear)
    {ω : FullOmega H.L H.m PrivCoord PrivVal} (hω : ω ∉ I.heatNumFail s y)
    {ctx : HeatExecCtx H.L} (hctx : ctx ∈ I.inputs s y ω) :
    (fun x : {w // w ∈ ctx.D.extCoords} => fullOmegaTrueSign ω x.1) ∉ concreteTotalNumFail ctx := by
  intro hf
  apply hω
  simp only [heatNumFail, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hJ, ctx, hctx, hf⟩

omit [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)] in
lemma trueSign_eq_of_agree (S : Finset (Torus3D H.L))
    {ω₁ ω₂ : FullOmega H.L H.m PrivCoord PrivVal}
    (hag : ∀ c ∈ fullSpatialSupport (m := H.m) privSite S, ω₁ c = ω₂ c)
    {x : Torus3D H.L} (hx : x ∈ S) : fullOmegaTrueSign ω₁ x = fullOmegaTrueSign ω₂ x := by
  have h0 : ω₁ (.inl x) = ω₂ (.inl x) := hag _ (by
    unfold fullSpatialSupport
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)))
  have h1 : (fun i => ω₁ (.inr (.inl (x, i)))) = (fun i => ω₂ (.inr (.inl (x, i)))) := by
    funext i
    exact hag _ (by
      unfold fullSpatialSupport
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.mpr ⟨(x, i), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩)
  unfold fullOmegaTrueSign
  rw [h1]
  exact congrArg (fun b => StageState.reverseSignAt b _ 1) h0

omit [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)] in
lemma heatTrialFail_iff_of_agree (S : Finset (Torus3D H.L)) (ctx : HeatExecCtx H.L)
    (hext : ctx.D.extCoords ⊆ S)
    {ω₁ ω₂ : FullOmega H.L H.m PrivCoord PrivVal}
    (hag : ∀ c ∈ fullSpatialSupport (m := H.m) privSite S, ω₁ c = ω₂ c) :
    heatTrialFailOmega ctx ω₁ ↔ heatTrialFailOmega ctx ω₂ := by
  unfold heatTrialFailOmega
  have : (fun x : {w // w ∈ ctx.D.extCoords} => fullOmegaTrueSign ω₁ x.1) =
      (fun x : {w // w ∈ ctx.D.extCoords} => fullOmegaTrueSign ω₂ x.1) :=
    funext fun x => trueSign_eq_of_agree S hag (hext x.2)
  rw [this]

lemma mem_inputs_iff_of_agree (I : HeatTrialInputs P H PrivCoord PrivVal P_priv privSite sw K)
    (s : Fin H.m) (y : Torus3D H.L) (ctx : HeatExecCtx H.L)
    {ω₁ ω₂ : FullOmega H.L H.m PrivCoord PrivVal}
    (hag : ∀ c ∈ fullSpatialSupport (m := H.m) privSite (heatBall H s y), ω₁ c = ω₂ c) :
    ctx ∈ I.inputs s y ω₁ ↔ ctx ∈ I.inputs s y ω₂ := by
  have h := I.local_occ s y ctx ω₁ ω₂ hag
  simpa using h

/-- Spatial support of `heatNumFail s y` lies in `B₁(y, t_{s+1}^{-11})`. -/
theorem heatNumFail_supp (I : HeatTrialInputs P H PrivCoord PrivVal P_priv privSite sw K)
    (s : Fin H.m) (y : Torus3D H.L) :
    ResetGeom.dependsOnlyOn
      (fullSpatialSupport (m := H.m) privSite
        (Finset.univ.filter fun u : Torus3D H.L =>
          (ResetGeom.torusL1Dist H.L y u : ℝ) ≤ (H.clock (s.val + 1)) ^ (-11 : ℝ)))
      (I.heatNumFail s y) := by
  intro ω₁ ω₂ hag
  have hag' : ∀ c ∈ fullSpatialSupport (m := H.m) privSite (heatBall H s y), ω₁ c = ω₂ c := hag
  have key : ∀ {ω₁ ω₂ : FullOmega H.L H.m PrivCoord PrivVal},
      (∀ c ∈ fullSpatialSupport (m := H.m) privSite (heatBall H s y), ω₁ c = ω₂ c) →
      ω₁ ∈ I.heatNumFail s y → ω₂ ∈ I.heatNumFail s y := by
    intro ω₁ ω₂ hag h
    simp only [heatNumFail, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    obtain ⟨hJ, ctx, hctx, hf⟩ := h
    refine ⟨hJ, ctx, (I.mem_inputs_iff_of_agree s y ctx hag).mp hctx, ?_⟩
    exact (heatTrialFail_iff_of_agree _ ctx (I.local_ext s y ω₁ ctx hctx) hag).mp hf
  exact ⟨key hag', key fun c hc => (hag' c hc).symm⟩

lemma clock_succ_le_clock0 (s : ℕ) : H.clock (s + 1) ≤ H.clock 0 := by
  unfold HorizonConfig.clock Replay.clockM
  rw [pow_zero, mul_one]
  exact mul_le_of_le_one_right (Replay.lambdaSq_nonneg P.hq0 P.hq_lt1 H.hm_pos)
    (pow_le_one₀ P.hq0.le P.hq_lt1.le)

/-- Conditional one-history cylinder covering of `heatNumFail s y` at the `clearingAnchor s y` node. -/
theorem heatNumFail_cyl (I : HeatTrialInputs P H PrivCoord PrivVal P_priv privSite sw K)
    (hsmall : H.clock 0 ≤ K.tStar)
    (s : Fin H.m) (y : Torus3D H.L) (hJ : s.val + 1 ≤ H.J_clear) :
    ∃ (α : Type) (_ : Fintype α) (A : Finset α)
      (C Fail : α → Finset (FullOmega H.L H.m PrivCoord PrivVal)),
      (∀ ω, (A.filter fun a => ω ∈ C a).card =
        Replay.cellCount (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds
          (.clearingAnchor s y)).biUnion (sw.dagCuts ω))) ∧
      (∀ a ∈ A, (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (Fail a) ≤
        Real.exp (-1 * (H.clock (s.val + 1)) ^ (-heatFailExp)) *
          (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (C a)) ∧
      I.heatNumFail s y ⊆ A.biUnion Fail := by
  classical
  let Aset : Finset (HeatExecCtx H.L) := Finset.univ.biUnion fun ω => I.inputs s y ω
  let α : Type := {c // c ∈ Aset}
  let C : α → Finset (FullOmega H.L H.m PrivCoord PrivVal) := fun a =>
    Finset.univ.filter fun ω => a.1 ∈ I.inputs s y ω
  let Fail : α → Finset (FullOmega H.L H.m PrivCoord PrivVal) := fun a =>
    (C a).filter fun ω => heatTrialFailOmega a.1 ω
  have hcount : ∀ ω, ((Finset.univ : Finset α).filter fun a => ω ∈ C a).card ≤
      Replay.cellCount (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds
        (.clearingAnchor s y)).biUnion (sw.dagCuts ω)) := by
    intro ω
    refine le_trans (le_of_eq ?_) (I.count s y hJ ω)
    refine Finset.card_bij (fun a _ => a.1) (fun a ha => ?_) (fun a₁ _ a₂ _ h => Subtype.ext h)
      (fun c hc => ⟨⟨c, Finset.mem_biUnion.mpr ⟨ω, Finset.mem_univ _, hc⟩⟩, ?_, rfl⟩)
    · have := (Finset.mem_filter.mp ha).2
      simpa [C] using this
    · simp [C, hc]
  have hfail : ∀ a ∈ (Finset.univ : Finset α),
      (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (Fail a) ≤
        Real.exp (-1 * (H.clock (s.val + 1)) ^ (-heatFailExp)) *
          (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv).eventProb (C a) := by
    intro a _
    obtain ⟨ω₀, _, hω₀⟩ := Finset.mem_biUnion.mp a.2
    obtain ⟨hK, ht_eq, hlam_eq, htf_eq⟩ := I.consts s y ω₀ a.1 hω₀
    have ht : a.1.D.inp.t ≤ K.tStar := by
      rw [ht_eq]; exact (clock_succ_le_clock0 s.val).trans hsmall
    have hC_past : ResetGeom.dependsOnlyOn
        (Finset.univ \ futureFlipCoords a.1.D.extCoords (s.val + 1)) (C a) := I.past s y a.1
    have hC_rep : ∀ ω ∈ C a, ∀ x ∈ a.1.D.extCoords,
        StageState.stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω x)
          (fun i => ω (.inr (.inl (x, i)))) (s.val + 1) = a.1.D.inp.b_ext x := by
      intro ω hω x hx
      exact I.rep s y ω a.1 (Finset.mem_filter.mp hω).2 x hx
    have h := heat_cyl_fail_le P H PrivCoord PrivVal P_priv K a.1 hK ht hlam_eq htf_eq
      (j := s.val + 1) (Nat.succ_pos _) s.isLt (C a) hC_past hC_rep
    rw [ht_eq] at h
    rw [neg_one_mul]
    convert h using 2
  obtain ⟨β, hβ, A', C', Fail', hcnt', hfail', hcov'⟩ :=
    pad_cylinder_count (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m PrivCoord PrivVal P_priv)
      (Finset.univ : Finset α) C Fail _ (Real.exp_pos _).le (I.heatNumFail s y) hcount hfail
      (by
        intro ω hω
        simp only [heatNumFail, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        obtain ⟨_, ctx, hctx, hf⟩ := hω
        refine Finset.mem_biUnion.mpr ⟨⟨ctx, Finset.mem_biUnion.mpr ⟨ω, Finset.mem_univ _, hctx⟩⟩,
          Finset.mem_univ _, ?_⟩
        simp only [Fail, C, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hctx, hf⟩)
  exact ⟨β, hβ, A', C', Fail', hcnt', hfail', hcov'⟩

end HeatTrialInputs

/-- **Part B: concrete `HeatProcessExecContract`** from Part A's DAG properties and the heat-trial
input map, under the small-clock condition `t_0 ≤ K.tStar`. Constants: `C_heat_cut` from
`SwDagProps`, `c_heat_fail = 1`, `γ_heat_fail = heatFailExp = 10^{-12}`. -/
def heatContract (sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite)
    {C_heat_cut : ℝ} (hsw : SwDagProps sw C_heat_cut) {K : HeatConsts}
    (I : HeatTrialInputs P H PrivCoord PrivVal P_priv privSite sw K)
    (hsmall : H.clock 0 ≤ K.tStar) :
    HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite sw where
  C_heat_cut := C_heat_cut
  hCheat_nn := hsw.hC_nn
  c_heat_fail := 1
  γ_heat_fail := heatFailExp
  hc_heat_pos := one_pos
  hγ_heat_pos := heatFailExp_pos
  hdagBound_heat := hsw.hheat
  hdag_step := hsw.hstep
  heatNumFail := I.heatNumFail
  heatNumFail_supp := I.heatNumFail_supp
  heatNumFail_cyl := I.heatNumFail_cyl hsmall

@[simp] lemma heatContract_heatNumFail (sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite)
    {C_heat_cut : ℝ} (hsw : SwDagProps sw C_heat_cut) {K : HeatConsts}
    (I : HeatTrialInputs P H PrivCoord PrivVal P_priv privSite sw K) (hsmall : H.clock 0 ≤ K.tStar) :
    (heatContract sw hsw I hsmall).heatNumFail = I.heatNumFail := rfl

lemma heatContract_consts (sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite)
    {C_heat_cut : ℝ} (hsw : SwDagProps sw C_heat_cut) {K : HeatConsts}
    (I : HeatTrialInputs P H PrivCoord PrivVal P_priv privSite sw K) (hsmall : H.clock 0 ≤ K.tStar) :
    (heatContract sw hsw I hsmall).C_heat_cut = C_heat_cut ∧
    (heatContract sw hsw I hsmall).c_heat_fail = 1 ∧
    (heatContract sw hsw I hsmall).γ_heat_fail = heatFailExp := ⟨rfl, rfl, rfl⟩

end

end Anderson3D.GapB
