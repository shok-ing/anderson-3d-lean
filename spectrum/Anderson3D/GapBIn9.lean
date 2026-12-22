import Anderson3D.GapBIn8

/-!
# Part B inputs, section 9: the stored decision at a clearing anchor

At an anchor `y`, from the records `R` in the input cell `K` and the sample `ω`:

* `decCtxs`  : the heat context of the component of `y` (at most one; none if `y` is not the chosen
  anchor `compAnchor` of its component, or the component is not eligible);
* `decCuts`  : the energy cuts added by the heat tree;
* `decAt e`  : the decision at an energy `e`: the installed set `V` and the failed set `F`.

Only the branch followed at `e` is run.  If its final state is completed with fewer than
`t^{-(1+e_h)}` heats and satisfies the five bounds (2) (`Accept`), then `V = B ∪ T_ext`; otherwise
`F = B ∪ T_ext`.  So every site whose sign was read ends in `V ∪ F`.

* `decCuts_rec`, `decAt_rec`       : only records in `recBall H s y` are read;
* `decCuts_sample`, `decAt_sample` : only the sample over `recBall H s y` is read;
* `dec_unread`                     : signs outside `V ∪ F` were not read: changing them changes neither
  the cell of `e` nor the decision;
* `card_decCuts_le`                : `log` of the number of cuts is at most `C (1 + z)^2`.
-/

namespace Anderson3D.GapBIn

open Set
open Anderson3D
open Anderson3D.StageState
open Anderson3D.StageTrans
open Anderson3D.AdaptiveHeat
open Anderson3D.HeatScores
open Anderson3D.HeatDynamics
open Anderson3D.HeatExec
open Anderson3D.ResetGeom
open Anderson3D.Multiscale
open Anderson3D.GapB
open AndersonTools
open AndersonTools.Freedman

noncomputable section

/-! ## Acceptance for one context -/

section Ctx

variable {L : ℕ} [NeZero L] {ctx : HeatExecCtx L}

/-- Test at the end of a followed branch. -/
structure Accept (C : ℝ) (r : RichHeatState ctx) : Prop where
  done : r.status = .completed
  card : (r.T_ext.card : ℝ) < ctx.D.inp.t ^ (-(1 + ehPar))
  bounds : ExteriorBounds r C

/-- Decision data: installed and failed sites. -/
structure HeatDecision (L : ℕ) where
  V : Finset (Torus3D L)
  F : Finset (Torus3D L)

/-- Component together with the exterior sites read by the branch. -/
def group (r : RichHeatState ctx) : Finset (Torus3D L) := ctx.D.inp.B ∪ r.T_ext

lemma mem_T_ext {r : RichHeatState ctx} {x : Torus3D L} :
    x ∈ r.T_ext ↔ ∃ h : x ∈ ctx.D.extCoords, (⟨x, h⟩ : {w // w ∈ ctx.D.extCoords}) ∈ r.readSet := by
  unfold RichHeatState.T_ext
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
    exact ⟨z.2, hz⟩
  · rintro ⟨h, hz⟩
    exact Finset.mem_image.mpr ⟨_, hz, rfl⟩

open Classical in
/-- Decision of one context with replies `ρ` at the energy `e`. -/
def ctxDec (C : ℝ) (ctx : HeatExecCtx L) (ρ : Replies ctx) (e : ℝ) : HeatDecision L where
  V := if Accept C (heatFinal ctx ρ e) then group (heatFinal ctx ρ e) else ∅
  F := if Accept C (heatFinal ctx ρ e) then ∅ else group (heatFinal ctx ρ e)

lemma ctxDec_accept {C : ℝ} {ρ : Replies ctx} {e : ℝ} (h : Accept C (heatFinal ctx ρ e)) :
    ctxDec C ctx ρ e = ⟨group (heatFinal ctx ρ e), ∅⟩ := by
  unfold ctxDec; rw [ite_eq_left h, ite_eq_left h]

lemma ctxDec_reject {C : ℝ} {ρ : Replies ctx} {e : ℝ} (h : ¬ Accept C (heatFinal ctx ρ e)) :
    ctxDec C ctx ρ e = ⟨∅, group (heatFinal ctx ρ e)⟩ := by
  unfold ctxDec; rw [ite_eq_right h, ite_eq_right h]

lemma ctxDec_union (C : ℝ) (ρ : Replies ctx) (e : ℝ) :
    (ctxDec C ctx ρ e).V ∪ (ctxDec C ctx ρ e).F = group (heatFinal ctx ρ e) := by
  classical
  by_cases h : Accept C (heatFinal ctx ρ e)
  · rw [ctxDec_accept h]; simp
  · rw [ctxDec_reject h]; simp

lemma ctxDec_congr {C : ℝ} {ρ ρ' : Replies ctx} {e e' : ℝ}
    (h : heatFinal ctx ρ e = heatFinal ctx ρ' e') : ctxDec C ctx ρ e = ctxDec C ctx ρ' e' := by
  unfold ctxDec; rw [h]

end Ctx

/-! ## Records, anchors and the input cell -/

variable {P : ScaleParams} {H : HorizonConfig P}

/-- Records cut off outside the ball of `y`. -/
def cutRec (H : HorizonConfig P) (s : Fin H.m) (y : Torus3D H.L) (R : Torus3D H.L → SiteRec) :
    Torus3D H.L → SiteRec := fun x => if x ∈ recBall H s y then R x else ⟨.auxiliary, 0, 0, false⟩

/-- Record of every site of a state. -/
def recFull {L : ℕ} [NeZero L] (st : GlobalStageState L) : Torus3D L → SiteRec := fun x =>
  ⟨(st.site x).kind, (st.site x).a, (st.site x).rStored, (st.site x).pending⟩

lemma cutRec_recFull (s : Fin H.m) (y : Torus3D H.L) (st : GlobalStageState H.L) :
    cutRec H s y (recFull st) = recOf (recBall H s y) st := rfl

lemma cutRec_congr {s : Fin H.m} {y : Torus3D H.L} {R R' : Torus3D H.L → SiteRec}
    (h : ∀ x ∈ recBall H s y, R x = R' x) : cutRec H s y R = cutRec H s y R' := by
  funext x
  unfold cutRec
  split_ifs with hx
  · exact h x hx
  · rfl

lemma recCore_cutRec_sub {s : Fin H.m} {y : Torus3D H.L} {R : Torus3D H.L → SiteRec} (t : ℝ) :
    recCore (cutRec H s y R) t y ⊆ recBall H s y := by
  refine (pendComp_subset _ _ _).trans fun x hx => ?_
  by_contra hn
  have h := (Finset.mem_filter.mp hx).2.2
  unfold cutRec at h
  rw [ite_eq_right hn] at h
  simp at h

open Classical in
/-- The site of a component at which its clearing step is taken: the translation covariant anchor
`unwrappedAnchor` if it lies in the component (always so for small components). -/
def compAnchor {L : ℕ} [NeZero L] (B : Finset (Torus3D L)) : Torus3D L :=
  if unwrappedAnchor B ∈ B then unwrappedAnchor B else if h : B.Nonempty then h.choose else 0

lemma compAnchor_mem {L : ℕ} [NeZero L] {B : Finset (Torus3D L)} (h : B.Nonempty) :
    compAnchor B ∈ B := by
  unfold compAnchor
  split_ifs with h1
  · exact h1
  · exact h.choose_spec

/-- Ends of the input cell. -/
def kLo (P : ScaleParams) (K : Set ℝ) : ℝ := sInf (K ∩ Ioo P.u P.v)
def kHi (P : ScaleParams) (K : Set ℝ) : ℝ := sSup (K ∩ Ioo P.u P.v)

/-- The input cell of `E`, as a set and as an interval. -/
theorem cell_of_sameCell {U : Finset ℝ} {E : ℝ} (hE : E ∈ Ioo P.u P.v) (hU : E ∉ U) :
    IsCell P U (kLo P {e | Replay.sameCell U E e}) (kHi P {e | Replay.sameCell U E e}) ∧
      E ∈ Ioo (kLo P {e | Replay.sameCell U E e}) (kHi P {e | Replay.sameCell U E e}) := by
  obtain ⟨lo, hi, hc, hEc⟩ := exists_cell hE hU
  have hb := hc.bounds
  have h1 : Ioo lo hi ⊆ {e | Replay.sameCell U E e} ∩ Ioo P.u P.v := fun e he =>
    ⟨fun c hcU => by
      have hno : ¬ (lo < c ∧ c < hi) := fun h => hc.not_mem h hcU
      constructor
      · intro h; by_contra hn
        exact hno ⟨he.1.trans_le (not_lt.mp hn), h.trans hEc.2⟩
      · intro h; by_contra hn
        exact hno ⟨hEc.1.trans_le (not_lt.mp hn), h.trans he.2⟩, hc.sub he⟩
  have h2 : ∀ e ∈ {e | Replay.sameCell U E e} ∩ Ioo P.u P.v, lo ≤ e ∧ e ≤ hi := fun e he => by
    constructor
    · rcases Finset.mem_insert.mp hc.1 with h | h
      · rw [h]; exact he.2.1.le
      · exact ((he.1 lo (Finset.mem_filter.mp h).1).mp hEc.1).le
    · rcases Finset.mem_insert.mp (cellEnd_mem P U lo) with h | h
      · rw [hc.2, h]; exact he.2.2.le
      · rw [← hc.2] at h
        by_contra hn
        exact absurd ((he.1 hi (Finset.mem_filter.mp h).1).mpr (not_le.mp hn)) (not_lt.mpr hEc.2.le)
  have hne : ({e | Replay.sameCell U E e} ∩ Ioo P.u P.v).Nonempty := ⟨E, h1 hEc⟩
  have hlo : kLo P {e | Replay.sameCell U E e} = lo := by
    refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt hne (fun e he => (h2 e he).1) fun w hw => ?_
    obtain ⟨e, he1, he2⟩ := exists_between (lt_min hw hb.2.1)
    exact ⟨e, h1 ⟨he1, he2.trans_le (min_le_right _ _)⟩, he2.trans_le (min_le_left _ _)⟩
  have hhi : kHi P {e | Replay.sameCell U E e} = hi := by
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt hne (fun e he => (h2 e he).2) fun w hw => ?_
    obtain ⟨e, he1, he2⟩ := exists_between (max_lt hw hb.2.1)
    exact ⟨e, h1 ⟨(le_max_right _ _).trans_lt he1, he2⟩, (le_max_left _ _).trans_lt he1⟩
  rw [hlo, hhi]
  exact ⟨hc, hEc⟩

/-! ## The decision -/

variable {PrivCoord : Type} {PrivVal : PrivCoord → Type}

/-- Signs seen by a context. -/
def reps (ctx : HeatExecCtx H.L) (ω : FullOmega H.L H.m PrivCoord PrivVal) : Replies ctx :=
  fun x => fullOmegaTrueSign ω x.1

/-- The anchor acts: clearing stage, `y` is the anchor of its component, the box lies in the ball, and
the heat context exists for all admissible core values. -/
def DecOK (P : ScaleParams) (H : HorizonConfig P) (B0 : ℕ) (s : Fin H.m) (y : Torus3D H.L)
    (R : Torus3D H.L → SiteRec) (lo hi : ℝ) : Prop :=
  s.val + 1 ≤ H.J_clear ∧ y = compAnchor (recCore R (H.clock (s.val + 1)) y) ∧
    recBox R (H.clock (s.val + 1)) y ⊆ recBall H s y ∧
    ∀ c : Torus3D H.L → ℝ, (∀ b, |c b| ≤ P.σ) → ∃ ctx, IsLocalCtx P H s.val B0 y R c lo hi ctx

open Classical in
/-- Heat context acted on at `y` (at most one). -/
def decCtxs (P : ScaleParams) (H : HorizonConfig P) (B0 : ℕ) (s : Fin H.m) (y : Torus3D H.L)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (R : Torus3D H.L → SiteRec) (K : Set ℝ) :
    Finset (HeatExecCtx H.L) :=
  if DecOK P H B0 s y (cutRec H s y R) (kLo P K) (kHi P K) then
    localCtxs P H s.val B0 y (cutRec H s y R) (coreVals s.val y (cutRec H s y R) ω) (kLo P K) (kHi P K)
  else ∅

open Classical in
/-- **Energy cuts added at the clearing anchor `y`.** -/
def decCuts (P : ScaleParams) (H : HorizonConfig P) (B0 : ℕ) (s : Fin H.m) (y : Torus3D H.L)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (R : Torus3D H.L → SiteRec) (K : Set ℝ) : Finset ℝ :=
  (decCtxs P H B0 s y ω R K).biUnion fun ctx => heatCuts ctx (reps ctx ω)

open Classical in
/-- **Decision at the clearing anchor `y`** at the energy `e`. -/
def decAt (P : ScaleParams) (H : HorizonConfig P) (B0 : ℕ) (C : ℝ) (s : Fin H.m) (y : Torus3D H.L)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (R : Torus3D H.L → SiteRec) (K : Set ℝ) (e : ℝ) :
    HeatDecision H.L where
  V := (decCtxs P H B0 s y ω R K).biUnion fun ctx => (ctxDec C ctx (reps ctx ω) e).V
  F := (decCtxs P H B0 s y ω R K).biUnion fun ctx => (ctxDec C ctx (reps ctx ω) e).F

variable {B0 : ℕ} {C : ℝ} {s : Fin H.m} {y : Torus3D H.L}
  {ω ω' : FullOmega H.L H.m PrivCoord PrivVal} {R R' : Torus3D H.L → SiteRec} {K : Set ℝ}

lemma abs_coreVals_le (P : ScaleParams) {H : HorizonConfig P} (s : ℕ) (y : Torus3D H.L)
    (R : Torus3D H.L → SiteRec) (ω : FullOmega H.L H.m PrivCoord PrivVal) (b : Torus3D H.L) :
    |coreVals s y R ω b| ≤ P.σ := by
  unfold coreVals
  split_ifs
  · rw [abs_mul, abs_of_pos P.hσ0]
    cases fullOmegaTrueSign ω b <;> simp [Anderson3D.signVal]
  · simpa using P.hσ0.le

/-- There is no context, or exactly one. -/
lemma decCtxs_cases (P : ScaleParams) (H : HorizonConfig P) (B0 : ℕ) (s : Fin H.m) (y : Torus3D H.L)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (R : Torus3D H.L → SiteRec) (K : Set ℝ) :
    (¬ DecOK P H B0 s y (cutRec H s y R) (kLo P K) (kHi P K) ∧ decCtxs P H B0 s y ω R K = ∅) ∨
    (DecOK P H B0 s y (cutRec H s y R) (kLo P K) (kHi P K) ∧
      ∃ ctx, decCtxs P H B0 s y ω R K = {ctx} ∧
      IsLocalCtx P H s.val B0 y (cutRec H s y R) (coreVals s.val y (cutRec H s y R) ω) (kLo P K)
        (kHi P K) ctx) := by
  unfold decCtxs
  split_ifs with h
  · refine Or.inr ⟨h, ?_⟩
    have hex := h.2.2.2 _ (abs_coreVals_le P s.val y (cutRec H s y R) ω)
    refine ⟨hex.choose, ?_, hex.choose_spec⟩
    unfold localCtxs; rw [dite_eq_left hex]
  · exact Or.inl ⟨h, rfl⟩

lemma decCuts_eq {ctx : HeatExecCtx H.L} (h : decCtxs P H B0 s y ω R K = {ctx}) :
    decCuts P H B0 s y ω R K = heatCuts ctx (reps ctx ω) := by
  classical
  unfold decCuts; rw [h, Finset.singleton_biUnion]

lemma decAt_eq {ctx : HeatExecCtx H.L} (h : decCtxs P H B0 s y ω R K = {ctx}) (e : ℝ) :
    decAt P H B0 C s y ω R K e = ctxDec C ctx (reps ctx ω) e := by
  classical
  unfold decAt; rw [h, Finset.singleton_biUnion, Finset.singleton_biUnion]

lemma decCuts_empty (h : decCtxs P H B0 s y ω R K = ∅) : decCuts P H B0 s y ω R K = ∅ := by
  unfold decCuts; rw [h]; rfl

lemma decAt_empty (h : decCtxs P H B0 s y ω R K = ∅) (e : ℝ) :
    decAt P H B0 C s y ω R K e = ⟨∅, ∅⟩ := by
  unfold decAt; rw [h]; rfl

lemma decCtxs_congr (h : ∀ x ∈ recCore (cutRec H s y R) (H.clock (s.val + 1)) y,
      fullOmegaTrueSign ω x = fullOmegaTrueSign ω' x) :
    decCtxs P H B0 s y ω R K = decCtxs P H B0 s y ω' R K := by
  have hc : coreVals s.val y (cutRec H s y R) ω = coreVals s.val y (cutRec H s y R) ω' := by
    funext x
    unfold coreVals
    split_ifs with hx
    · rw [h x hx]
    · rfl
  unfold decCtxs
  rw [hc]

/-! ### What the decision reads -/

theorem decCuts_rec (h : ∀ x ∈ recBall H s y, R x = R' x) :
    decCuts P H B0 s y ω R K = decCuts P H B0 s y ω R' K := by
  unfold decCuts decCtxs; rw [cutRec_congr h]

theorem decAt_rec (h : ∀ x ∈ recBall H s y, R x = R' x) :
    decAt P H B0 C s y ω R K = decAt P H B0 C s y ω R' K := by
  funext e; unfold decAt decCtxs; rw [cutRec_congr h]

lemma reps_congr_of_ball {ctx : HeatExecCtx H.L} {c : Torus3D H.L → ℝ} {lo hi : ℝ}
    (hok : DecOK P H B0 s y (cutRec H s y R) lo hi)
    (hctx : IsLocalCtx P H s.val B0 y (cutRec H s y R) c lo hi ctx)
    (h : ∀ x ∈ recBall H s y, fullOmegaTrueSign ω x = fullOmegaTrueSign ω' x) :
    reps ctx ω = reps ctx ω' := by
  funext x
  refine h x.1 (hok.2.2.1 (hctx.inp.Q_eq ▸ ctx.D.inp.hA0_sub_Q ?_))
  exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp x.2).1).1

/-- Only the signs in the ball are read. -/
theorem dec_sign (h : ∀ x ∈ recBall H s y, fullOmegaTrueSign ω x = fullOmegaTrueSign ω' x) :
    decCuts P H B0 s y ω R K = decCuts P H B0 s y ω' R K ∧
      decAt P H B0 C s y ω R K = decAt P H B0 C s y ω' R K := by
  have hcc : decCtxs P H B0 s y ω R K = decCtxs P H B0 s y ω' R K :=
    decCtxs_congr fun x hx => h x (recCore_cutRec_sub _ hx)
  rcases decCtxs_cases P H B0 s y ω R K with ⟨_, h1⟩ | ⟨hok, ctx, h1, hctx⟩
  · have h2 := hcc.symm.trans h1
    refine ⟨by rw [decCuts_empty h1, decCuts_empty h2], funext fun e => ?_⟩
    rw [decAt_empty h1, decAt_empty h2]
  · have h2 := hcc.symm.trans h1
    have hr := reps_congr_of_ball hok hctx h
    refine ⟨by rw [decCuts_eq h1, decCuts_eq h2, hr], funext fun e => ?_⟩
    rw [decAt_eq h1, decAt_eq h2, hr]

section Sample

variable [Fintype PrivCoord] [DecidableEq PrivCoord] {privSite : PrivCoord → Torus3D H.L}

theorem decCuts_sample (h : ∀ c ∈ fullSpatialSupport (m := H.m) privSite (recBall H s y), ω c = ω' c) :
    decCuts P H B0 s y ω R K = decCuts P H B0 s y ω' R K :=
  (dec_sign (C := 0) fun _ hx => HeatTrialInputs.trueSign_eq_of_agree _ h hx).1

theorem decAt_sample (h : ∀ c ∈ fullSpatialSupport (m := H.m) privSite (recBall H s y), ω c = ω' c) :
    decAt P H B0 C s y ω R K = decAt P H B0 C s y ω' R K :=
  (dec_sign fun _ hx => HeatTrialInputs.trueSign_eq_of_agree _ h hx).2

end Sample

/-- **Unread signs.** Let `e` be in the input interval, off the cuts. If the true signs of `ω` and `ω'`
agree on `V ∪ F` of the decision at `e`, then the cell of `e` and the decision at `e` are the same. -/
theorem dec_unread {e : ℝ} (he : e ∈ Ioo (kLo P K) (kHi P K)) (he' : e ∉ decCuts P H B0 s y ω R K)
    (h : ∀ x ∈ (decAt P H B0 C s y ω R K e).V ∪ (decAt P H B0 C s y ω R K e).F,
      fullOmegaTrueSign ω x = fullOmegaTrueSign ω' x) :
    e ∉ decCuts P H B0 s y ω' R K ∧
    (∀ E, Replay.sameCell (decCuts P H B0 s y ω R K) e E ↔
      Replay.sameCell (decCuts P H B0 s y ω' R K) e E) ∧
    decAt P H B0 C s y ω' R K e = decAt P H B0 C s y ω R K e := by
  classical
  rcases decCtxs_cases P H B0 s y ω R K with ⟨hno, h1⟩ | ⟨hok, ctx, h1, hctx⟩
  · have h2 : decCtxs P H B0 s y ω' R K = ∅ := by unfold decCtxs; rw [ite_eq_right hno]
    rw [decCuts_empty h1, decCuts_empty h2, decAt_empty h1, decAt_empty h2]
    exact ⟨by simp, fun _ => Iff.rfl, rfl⟩
  · rw [decAt_eq h1, ctxDec_union] at h
    have h2 : decCtxs P H B0 s y ω' R K = {ctx} := by
      rw [← h1]
      refine (decCtxs_congr fun x hx => h x ?_).symm
      exact Finset.mem_union_left _ (hctx.inp.B_eq ▸ hx)
    have heI : e ∈ Ioo ctx.D.E_lo ctx.D.E_hi := by rw [hctx.lo_eq, hctx.hi_eq]; exact he
    have hag : ∀ x ∈ (heatFinal ctx (reps ctx ω) e).readSet, reps ctx ω x = reps ctx ω' x := fun x hx =>
      h x.1 (Finset.mem_union_right _ (mem_T_ext.mpr ⟨x.2, hx⟩))
    rw [decCuts_eq h1] at he' ⊢
    rw [decCuts_eq h2, decAt_eq h1, decAt_eq h2]
    obtain ⟨g1, g2⟩ := heatCuts_congr heI he' hag
    exact ⟨g1, g2, ctxDec_congr (heatAddr_congr heI hag).2⟩

/-! ### Count -/

/-- Explicit bound for the number of cuts at a clearing anchor of stage `s + 1`. -/
def decBound (P : ScaleParams) (H : HorizonConfig P) (s : ℕ) : ℕ :=
  (Nat.ceil (heatEntryCin P * H.clock (s + 1) ^ (-6040 : ℝ)) + 1) * 2 +
    (Nat.ceil (heatEntryCin P * H.clock (s + 1) ^ (-6040 : ℝ)) + 1) *
      (Nat.ceil (4 * H.clock (s + 1) ^ (-80 : ℝ)) + 1) ^
        (Nat.ceil (4 * (1 + Replay.logClock (H.clock (s + 1)))) + 4) *
      ((Nat.ceil (4 * H.clock (s + 1) ^ (-80 : ℝ)) + 1) * 2)

/-- Count of the cuts, for all records and all cells. -/
theorem card_decCuts_le (ω : FullOmega H.L H.m PrivCoord PrivVal) (R : Torus3D H.L → SiteRec)
    (K : Set ℝ) : (decCuts P H B0 s y ω R K).card ≤ decBound P H s.val := by
  classical
  rcases decCtxs_cases P H B0 s y ω R K with ⟨_, h1⟩ | ⟨_, ctx, h1, hctx⟩
  · unfold decCuts; rw [h1]; simp
  · unfold decCuts
    rw [h1, Finset.singleton_biUnion]
    refine (card_heatCuts_le _).trans (le_of_eq ?_)
    have hC : ctx.D.C_in = heatEntryCin P := hctx.consts.2.1
    have ht : ctx.D.inp.t = H.clock (s.val + 1) := hctx.inp.t_eq
    have hcard : Fintype.card (Addr ctx) = ctx.M_init * ctx.M_child ^ ctx.J_max := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    unfold HeatExecCtx.M_init HeatExecCtx.M_child HeatExecCtx.J_max decBound
    rw [hC, ht]

/-- **The count is quasi-polynomial**: `log (decBound + 1) ≤ C (1 + z)^2`. -/
theorem decBound_le (P : ScaleParams) : ∃ C t₀ : ℝ, 0 ≤ C ∧ 0 < t₀ ∧
    ∀ (H : HorizonConfig P) (s : ℕ), H.clock (s + 1) ≤ t₀ →
      ((decBound P H s + 1 : ℕ) : ℝ) ≤ Real.exp (C * (1 + Replay.logClock (H.clock (s + 1))) ^ 2) := by
  obtain ⟨C, t₀, hC, ht₀, ht₁, h⟩ := heat_tree_schedule_and_address_count (one_le_heatEntryCin P)
  refine ⟨2 * C + 5, t₀, by linarith, ht₀, fun H s hs => ?_⟩
  have hb := (h _ (H.clock_pos (s + 1)) hs).2
  unfold decBound
  set I := Nat.ceil (heatEntryCin P * H.clock (s + 1) ^ (-6040 : ℝ)) + 1 with hI
  set M := Nat.ceil (4 * H.clock (s + 1) ^ (-80 : ℝ)) + 1 with hM
  set J := Nat.ceil (4 * (1 + Replay.logClock (H.clock (s + 1)))) + 4 with hJ
  set z := Replay.logClock (H.clock (s + 1))
  have hz : 0 ≤ z := by
    unfold z Replay.logClock
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ (H.clock_pos _), one_mul]
    exact H.clock_le_one _
  have hI1 : 1 ≤ I := by omega
  have hM1 : 1 ≤ M := by omega
  have hMJ : M ≤ M ^ J := Nat.le_self_pow (by omega) M
  have hA1 : 1 ≤ I * M ^ J := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h1 : I ≤ I * M ^ J := Nat.le_mul_of_pos_right _ (by positivity)
  have h2 : M ≤ I * M ^ J := hMJ.trans (Nat.le_mul_of_pos_left _ (by omega))
  have h3 : I * 2 + I * M ^ J * (M * 2) + 1 ≤ 5 * (I * M ^ J) ^ 2 := by nlinarith
  have h4 : ((I * 2 + I * M ^ J * (M * 2) + 1 : ℕ) : ℝ) ≤ 5 * ((I * M ^ J : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast h3
  refine h4.trans ?_
  have h5 : ((I * M ^ J : ℕ) : ℝ) ^ 2 ≤ Real.exp (C * (1 + z) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2
  have h6 : (5 : ℝ) ≤ Real.exp (5 * (1 + z) ^ 2) := by
    have := Real.add_one_le_exp (5 * (1 + z) ^ 2)
    nlinarith
  calc 5 * ((I * M ^ J : ℕ) : ℝ) ^ 2 ≤ Real.exp (5 * (1 + z) ^ 2) * Real.exp (C * (1 + z) ^ 2) ^ 2 :=
        mul_le_mul h6 h5 (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((2 * C + 5) * (1 + z) ^ 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring

end

end Anderson3D.GapBIn
