import Anderson3D.MultiscaleInduction

/-!
# Part C obstruction: `endpoint_clean_and_terminal_split` is not satisfiable as stated

The field `CommitResetExecContract.endpoint_clean_and_terminal_split` (ReplayDAG.lean) quantifies over
an ARBITRARY stage-`H.m` family `st_m` that is legal outside a finite cut set, not over the family
produced by the run.  `LegalStageBoundary` never constrains the `pending` flag except through the
conditional field `endpoint_clean` (which is vacuous once `pendingSet ≠ ∅`).  Hence setting every
`pending` flag of a legal state to `true` gives another legal state (`legal_allPending`) whose
pending set is the (nonempty) active set.  Feeding that family to the field shows:

* `commitContract_endpoint_forces_discard`: for ANY contract `cm` and ANY `ω`, if some legal
  stage-`H.m` family exists then `ω` lies in the global discard (`stagePendingEv H.J_clear` or
  `postCutoffAbort`).
* `globalDiscardEvent_eq_univ`: since `finalStage_legal` provides such a family for every `ω`,
  `globalDiscardEvent P H I = Finset.univ` for every `I : StageReplayInputs P H` (given `S0`).
* `globalDiscardEvent_eventProb_eq_one`: its probability is `1`.

So any `I` would make the discard bound of `globalDiscardEvent_prob_le` read `1 ≤ C_disc t_m^θ`,
i.e. the contract cannot be built faithfully at small `t_m`.
-/

namespace Anderson3D.GapC

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

/-- The same stage state with every `pending` flag set to `true`. -/
def allPending {L : ℕ} [NeZero L] (st : GlobalStageState L) : GlobalStageState L :=
  { st with site := fun i => { st.site i with pending := true } }

lemma allPending_pendingSet {L : ℕ} [NeZero L] (st : GlobalStageState L) :
    (allPending st).pendingSet = st.activeSet := by
  ext i
  simp [allPending, GlobalStageState.pendingSet, GlobalStageState.activeSet]

lemma allPending_stage {L : ℕ} [NeZero L] (st : GlobalStageState L) :
    (allPending st).stage = st.stage := rfl

/-- Legality ignores the `pending` flag (apart from the vacuous `endpoint_clean`). -/
theorem legal_allPending {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool}
    {st : GlobalStageState H.L} (h : LegalStageBoundary P H η st) :
    LegalStageBoundary P H η (allPending st) where
  stage_le := h.stage_le
  t_eq := h.t_eq
  t0_eq := h.t0_eq
  E_mem := h.E_mem
  term_true := h.term_true
  coupled_cons := h.coupled_cons
  endpoint_clean := fun _ hp i hi => by
    have hi' : i ∈ (allPending st).pendingSet := by
      rw [allPending_pendingSet]; exact hi
    rw [hp] at hi'
    exact absurd hi' (Finset.notMem_empty i)
  inv_right := h.inv_right
  inv_left := h.inv_left
  exact_reset := h.exact_reset
  stored_prec := h.stored_prec
  r_bounds := h.r_bounds
  A_bounds := h.A_bounds
  ell_bounds := h.ell_bounds
  a_bound := h.a_bound
  kappa_bounds := h.kappa_bounds
  shifted_cap := h.shifted_cap
  fourth_cap := h.fourth_cap
  spatial_decay := h.spatial_decay
  form_broad := h.form_broad
  form_sharp := h.form_sharp
  collapsed_metric := h.collapsed_metric
  active_frac := h.active_frac

/-- A legal state has a nonempty active set (`active_frac` with `L ≥ 1`). -/
lemma legal_activeSet_nonempty {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool}
    {st : GlobalStageState H.L} (h : LegalStageBoundary P H η st) : st.activeSet.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro he
  have h1 := h.active_frac
  rw [he, Finset.card_empty] at h1
  have hL : 0 < H.L := Nat.pos_of_ne_zero (NeZero.ne H.L)
  have : 0 < H.L ^ 3 := pow_pos hL 3
  omega

/-- **Obstruction.** For any commit contract `cm` and any sample `ω`, the existence of a single
legal stage-`H.m` family outside a finite cut set forces `ω` into the global discard. -/
theorem commitContract_endpoint_forces_discard
    {P : ScaleParams} {H : HorizonConfig P}
    {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
    {privSite : PrivCoord → Torus3D H.L}
    {sw : SweepResetExecContract P H PrivCoord PrivVal P_priv privSite}
    {ht : HeatProcessExecContract P H PrivCoord PrivVal P_priv privSite sw}
    (cm : CommitResetExecContract P H PrivCoord PrivVal P_priv privSite sw ht)
    (ω : FullOmega H.L H.m PrivCoord PrivVal)
    (st_m : ℝ → GlobalStageState H.L) (finalCuts : Finset ℝ)
    (hleg : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (finalCuts : Set ℝ) →
      (st_m E).stage = H.m ∧ LegalStageBoundary P H (fullOmegaTrueSign ω) (st_m E)) :
    (∃ x, ω ∈ cm.stagePendingEv H.J_clear x) ∨
      (∃ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val ∧ ω ∈ cm.postCutoffAbort s y) := by
  by_contra hcon
  have hnoPend : ∀ x : Torus3D H.L, ω ∉ cm.stagePendingEv H.J_clear x :=
    fun x hx => hcon (Or.inl ⟨x, hx⟩)
  have hnoAbort : ∀ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val → ω ∉ cm.postCutoffAbort s y :=
    fun s y hs hy => hcon (Or.inr ⟨s, y, hs, hy⟩)
  have hleg' : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (finalCuts : Set ℝ) →
      (allPending (st_m E)).stage = H.m ∧
        LegalStageBoundary P H (fullOmegaTrueSign ω) (allPending (st_m E)) :=
    fun E hE hnc => ⟨(hleg E hE hnc).1, legal_allPending (hleg E hE hnc).2⟩
  have hclean := (cm.endpoint_clean_and_terminal_split ω (fun E => allPending (st_m E)) finalCuts
    hleg' hnoPend hnoAbort).1
  obtain ⟨E, hE, hnc⟩ := (Set.Ioo_infinite P.huv).exists_notMem_finset finalCuts
  have h0 := hclean E hE hnc
  rw [allPending_pendingSet] at h0
  have hne := legal_activeSet_nonempty (hleg E hE hnc).2
  rw [h0] at hne
  exact Finset.not_nonempty_empty hne

/-- **Obstruction, run form.** For every `I : StageReplayInputs P H` (and stage-0 data `S0`),
every sample is globally discarded. -/
theorem globalDiscardEvent_eq_univ (P : ScaleParams) (H : HorizonConfig P)
    (S0 : Stage0StartData P H) (I : StageReplayInputs P H) :
    globalDiscardEvent P H I = Finset.univ := by
  ext ω
  simp only [Finset.mem_univ, iff_true]
  rcases commitContract_endpoint_forces_discard I.cm ω (finalStageState P H S0 I ω)
      (finalStageCuts P H S0 I ω) (fun E hE hnc => finalStage_legal P H S0 I ω hE hnc) with
    ⟨x, hx⟩ | ⟨s, y, hs, hy⟩
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hx⟩)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(s, y), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩,
        Finset.mem_univ _⟩, hy⟩)

/-- The global discard has probability one for every `StageReplayInputs`. -/
theorem globalDiscardEvent_eventProb_eq_one (P : ScaleParams) (H : HorizonConfig P)
    (S0 : Stage0StartData P H) (I : StageReplayInputs P H) :
    (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv).eventProb
      (globalDiscardEvent P H I) = 1 := by
  rw [globalDiscardEvent_eq_univ P H S0 I]
  exact (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv).sum_prob_eq_one

end

end Anderson3D.GapC
