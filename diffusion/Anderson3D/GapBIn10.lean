import Anderson3D.GapBIn9
import Anderson3D.GapCGeoCommit

/-!
# Part B inputs, section 10: the stored decision is the right one for the state

Along the run (`PostSweepReplay`), at an energy `E` off the cuts, let `st` be the state after the first
reset and take at every anchor `y` the decision `decAt` from the records of `st`.

* `clearing_outcome` : for every eligible component `B`, the decision at `compAnchor B` is that of the
  followed branch of the heat context of `B` in `st`, one of the contexts of `heatInputs`. The installed
  values are the true ones. If accepted, `HeatClearingSuccessBounds` holds at the energy `E` itself.
* `decAt_owner`      : a nonempty decision belongs to an eligible component.
* `clearingRule`     : the union of all decisions satisfies `GapC.ClearingRule`; the only hypothesis on
  the outcome is that a component which is not installed has a birth leaf nearby.
* `decAt_rep`        : the decision at a representative of the refined cell is the decision at `E`.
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

set_option linter.unusedSectionVars false

variable {P : ScaleParams} {H : HorizonConfig P}

/-- The magnitude of a heated site is `σ`. -/
lemma heatTargetMag_eq (H : HorizonConfig P) : heatTargetMag H.lam (H.clock H.m) = P.σ := by
  unfold heatTargetMag
  rw [H.lam_sq]
  have hq : (1 : ℝ) - P.q ^ H.m ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ P.hq0.le P.hq_lt1 H.hm_pos.ne')).ne'
  have h : Replay.lambdaSq P.σ P.q H.m - H.clock H.m = P.σ ^ 2 := by
    unfold HorizonConfig.clock Replay.clockM Replay.lambdaSq
    field_simp
  rw [h, Real.sqrt_sq P.hσ0.le]

/-- Constant of the success bounds. -/
def cOut (P : ScaleParams) (C : ℝ) : ℝ := max (2 * (5 / 4 * C) + 8) (10000 / (min (heatEntryCD P) 1) ^ 4)

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    {privSite : PrivCoord → Torus3D H.L}
    {pre : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
      StageTransitionOutput P H (fullOmegaTrueSign ω) s.val}
    {node : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ}

/-- Input cell of the anchor `y` at the energy `E`. -/
def inCell (node : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (y : Torus3D H.L) (E : ℝ) : Set ℝ :=
  {e | Replay.sameCell (node ω s y) E e}

/-- Decision at the anchor `y` and the energy `E` along the run. -/
def runDec (pre : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
      StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (node : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ) (B0 : ℕ) (C : ℝ)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (E : ℝ) (y : Torus3D H.L) :
    HeatDecision H.L :=
  decAt P H B0 C s y ω (recFull ((pre ω s).nextState E)) (inCell node ω s y E) E

/-- Installed sites at the energy `E`. -/
def runV (pre : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
      StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (node : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ) (B0 : ℕ) (C : ℝ)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (E : ℝ) : Finset (Torus3D H.L) :=
  Finset.univ.biUnion fun y => (runDec pre node B0 C ω s E y).V

/-- Failed sites at the energy `E`. -/
def runF (pre : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
      StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (node : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ) (B0 : ℕ) (C : ℝ)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m) (E : ℝ) : Finset (Torus3D H.L) :=
  Finset.univ.biUnion fun y => (runDec pre node B0 C ω s E y).F

/-- **The decision at a representative of the refined cell is the decision at `E`.** -/
theorem decAt_rep {B0 : ℕ} {C : ℝ} {s : Fin H.m} {y : Torus3D H.L}
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {R : Torus3D H.L → SiteRec} {K : Set ℝ} {e E : ℝ}
    (he : e ∈ Ioo (kLo P K) (kHi P K)) (hE : E ∈ Ioo (kLo P K) (kHi P K))
    (he' : e ∉ decCuts P H B0 s y ω R K) (hE' : E ∉ decCuts P H B0 s y ω R K)
    (hs : Replay.sameCell (decCuts P H B0 s y ω R K) E e) :
    decAt P H B0 C s y ω R K e = decAt P H B0 C s y ω R K E := by
  rcases decCtxs_cases P H B0 s y ω R K with ⟨_, h1⟩ | ⟨_, ctx, h1, hctx⟩
  · rw [decAt_empty h1, decAt_empty h1]
  · rw [decCuts_eq h1] at he' hE' hs
    rw [decAt_eq h1, decAt_eq h1]
    rw [← hctx.lo_eq, ← hctx.hi_eq] at he hE
    exact ctxDec_congr (heatFinal_const hE he hE' he' hs).2.symm

/-- Two components with a common site are equal. -/
lemma comp_unique {L : ℕ} [NeZero L] {S : Finset (Torus3D L)} {R : ℕ} {B B' : Finset (Torus3D L)}
    (h : B ∈ pendComponents S R) (h' : B' ∈ pendComponents S R) {y : Torus3D L} (hy : y ∈ B)
    (hy' : y ∈ B') : B = B' := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp h'
  exact (pendComp_eq_of_mem hy).symm.trans (pendComp_eq_of_mem hy')

lemma comp_nonempty {L : ℕ} [NeZero L] {S : Finset (Torus3D L)} {R : ℕ} {B : Finset (Torus3D L)}
    (h : B ∈ pendComponents S R) : B.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
  exact ⟨x, mem_pendComp_self hx⟩

section Run

variable (hrep : PostSweepReplay P H PrivCoord PrivVal privSite pre node) {B0 : ℕ} {C : ℝ}
  (hok : ∀ s : Fin H.m, s.val + 1 ≤ H.J_clear → HeatEntryClockOK P (H.clock (s.val + 1)))
  {s : Fin H.m} {ω : FullOmega H.L H.m PrivCoord PrivVal} {E : ℝ}
  (hE : E ∈ Ioo P.u P.v) (hF : E ∉ (pre ω s).stageCuts)

include hrep hok hE hF

/-- What is known of a context acted on along the run. -/
lemma owner {y : Torus3D H.L} (hU : E ∉ node ω s y) {ctx : HeatExecCtx H.L}
    (hctx : decCtxs P H B0 s y ω (recFull ((pre ω s).nextState E)) (inCell node ω s y E) = {ctx}) :
    ctx ∈ heatInputs pre node B0 s y ω ∧ E ∈ Ioo ctx.D.E_lo ctx.D.E_hi ∧
      ctx.D.inp.B ∈ eligibleSmallComponents ((pre ω s).nextState E)
        (clearingRConn ((pre ω s).nextState E).t) ∧
      y = compAnchor ctx.D.inp.B ∧ BoxOfState P H ((pre ω s).nextState E) ctx.D.inp.B ctx.D.inp ∧
      ∀ b ∈ ctx.D.inp.B, ctx.D.y_core_fin b = P.σ * Anderson3D.signVal (fullOmegaTrueSign ω b) := by
  classical
  obtain ⟨hcell, hEc⟩ := cell_of_sameCell hE hU
  rcases decCtxs_cases P H B0 s y ω (recFull ((pre ω s).nextState E)) (inCell node ω s y E) with
    ⟨_, h1⟩ | ⟨hd, ctx', h1, hc⟩
  · rw [h1] at hctx
    exact absurd (hctx ▸ Finset.mem_singleton_self ctx) (Finset.notMem_empty _)
  · obtain rfl : ctx = ctx' := Finset.singleton_injective (hctx.symm.trans h1)
    have hJ := hd.1
    have hmem : ctx ∈ heatInputs pre node B0 s y ω := by
      refine (mem_heatInputs pre node B0).mpr ⟨hJ, _, _, hcell, ?_⟩
      rw [← recAt_eq hrep hJ hcell hEc hF, ← cutRec_recFull]
      have h2 := Finset.mem_singleton_self ctx
      rw [← hctx] at h2
      unfold decCtxs at h2
      rwa [ite_eq_left hd] at h2
    have hEin : E ∈ Ioo ctx.D.E_lo ctx.D.E_hi := by rw [hc.lo_eq, hc.hi_eq]; exact hEc
    obtain ⟨g1, _, g3, _, g5⟩ := (heatInputs_sound hrep hok hmem).2 E hEin hF
    refine ⟨hmem, hEin, g1, ?_, g3, g5⟩
    rw [hc.inp.B_eq]; exact hd.2.1

variable (hlam : H.lam ≤ (heatConstsOf P B0).lamStar) (hsmall : H.clock 0 ≤ (heatConstsOf P B0).tStar)

include hlam hsmall

/-- **An eligible component is acted on at its anchor.** -/
theorem acts (hJ : s.val + 1 ≤ H.J_clear) {B : Finset (Torus3D H.L)}
    (hB : B ∈ eligibleSmallComponents ((pre ω s).nextState E)
      (clearingRConn ((pre ω s).nextState E).t)) (hU : E ∉ node ω s (compAnchor B)) :
    ∃ ctx, decCtxs P H B0 s (compAnchor B) ω (recFull ((pre ω s).nextState E))
      (inCell node ω s (compAnchor B) E) = {ctx} ∧ ctx.D.inp.B = B := by
  classical
  obtain ⟨hst, hleg⟩ := (pre ω s).legal_next E hE hF
  have ht : ((pre ω s).nextState E).t = H.clock (s.val + 1) := by rw [hleg.t_eq, hst]
  obtain ⟨hBc, hBs⟩ := Finset.mem_filter.mp hB
  obtain ⟨x₀, hx₀, hx₁⟩ := Finset.mem_image.mp hBc
  have hyB : compAnchor B ∈ B := compAnchor_mem (comp_nonempty hBc)
  generalize hy : compAnchor B = y at hyB hU ⊢
  obtain ⟨hcell, hEc⟩ := cell_of_sameCell hE hU
  have hyP : y ∈ ((pre ω s).nextState E).pendingSet := pendComp_subset _ _ _ (hx₁ ▸ hyB)
  have hBy : pendComp ((pre ω s).nextState E).pendingSet (clearingRConn ((pre ω s).nextState E).t) y =
      B := by
    rw [← hx₁]; exact pendComp_eq_of_mem (hx₁ ▸ hyB)
  have hyW : y ∈ recBall H s y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [torusL1Dist_self, Nat.cast_zero]; exact Real.rpow_nonneg (H.clock_pos _).le _⟩
  have hR := cutRec_recFull s y ((pre ω s).nextState E)
  have hyR : y ∈ recPend (recOf (recBall H s y) ((pre ω s).nextState E)) := by
    rw [recPend_recOf]; exact Finset.mem_inter.mpr ⟨hyP, hyW⟩
  have hsub : recCore (recOf (recBall H s y) ((pre ω s).nextState E)) (H.clock (s.val + 1)) y ⊆ B := by
    rw [← hBy, ht]
    unfold recCore
    rw [recPend_recOf]
    intro z hz
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp h1).1, pendConn_mono Finset.inter_subset_left h2⟩
  have hsm : ((recCore (recOf (recBall H s y) ((pre ω s).nextState E)) (H.clock (s.val + 1)) y).card : ℝ) ≤
      H.clock (s.val + 1) ^ (-Freedman.nuPar) :=
    (le_trans (by exact_mod_cast Finset.card_le_card hsub) hBs).trans_eq (by rw [ht])
  obtain ⟨h1, _, h3⟩ := recCore_eq hleg hst (hok s hJ) hyP hsm
  rw [hBy] at h1
  have hd : DecOK P H B0 s y (cutRec H s y (recFull ((pre ω s).nextState E)))
      (kLo P (inCell node ω s y E)) (kHi P (inCell node ω s y E)) := by
    rw [hR]
    refine ⟨hJ, by rw [h1, hy], h3, fun c hc => ?_⟩
    exact exists_localCtx (pre ω s).nextState hJ (hok s hJ) B0 hlam hsmall (pre ω s).stageCuts
      hcell.bounds.2.1 hcell.bounds.1 hcell.bounds.2.2
      (fun E' g1 g2 => (pre ω s).legal_next E' (hcell.sub g1) g2)
      (fun E' g1 g2 => hrep.energy ω s hJ E' (hcell.sub g1) g2)
      (fun E' g1 g2 => hrep.coupled ω s hJ E' (hcell.sub g1) g2)
      (fun E' g1 g2 => (recAt_eq hrep hJ hcell g1 g2).trans (recAt_eq hrep hJ hcell hEc hF).symm)
      hyR hsm fun b _ => hc b
  rcases decCtxs_cases P H B0 s y ω (recFull ((pre ω s).nextState E)) (inCell node ω s y E) with
    ⟨hno, _⟩ | ⟨_, ctx, h4, hc⟩
  · exact absurd hd hno
  · refine ⟨ctx, h4, ?_⟩
    rw [hc.inp.B_eq, hR]; exact h1

omit hrep hok hE hF hlam hsmall in
/-- Values after the installation: the true ones on `B ∪ T_ext`, the stored ones elsewhere. -/
lemma installed_values {st : GlobalStageState H.L} {ctx : HeatExecCtx H.L} (a : Addr ctx)
    (hbox : BoxOfState P H st ctx.D.inp.B ctx.D.inp) (htf : ctx.D.inp.t_f = H.clock H.m)
    (hcore : ∀ b ∈ ctx.D.inp.B, ctx.D.y_core_fin b = P.σ * Anderson3D.signVal (fullOmegaTrueSign ω b)) :
    (∀ x ∈ group (richRun ctx a ctx.N (reps ctx ω)),
      ctx.ySharpOf (richRun ctx a ctx.N (reps ctx ω)).yCur x =
        ((P.σ * Anderson3D.signVal (fullOmegaTrueSign ω x) : ℝ) : ℂ)) ∧
    ∀ x ∈ ctx.D.inp.Q, x ∉ group (richRun ctx a ctx.N (reps ctx ω)) →
      ctx.ySharpOf (richRun ctx a ctx.N (reps ctx ω)).yCur x = st.storedDiag x := by
  obtain ⟨_, _, h3, h4⟩ := richRun_basic ctx a ctx.N (reps ctx ω)
  constructor
  · intro x hx
    unfold HeatExecCtx.ySharpOf
    by_cases hxB : x ∈ ctx.D.inp.B
    · rw [ite_eq_left hxB, hcore x hxB]
    · rw [ite_eq_right hxB]
      obtain ⟨hxe, hxr⟩ := mem_T_ext.mp ((Finset.mem_union.mp hx).resolve_left hxB)
      rw [h3 _ hxr, hbox.lam_eq, htf, heatTargetMag_eq]
      unfold reps
      cases fullOmegaTrueSign ω x <;> simp [Anderson3D.signVal]
  · intro x hxQ hx
    have hxB : x ∉ ctx.D.inp.B := fun h => hx (Finset.mem_union_left _ h)
    unfold HeatExecCtx.ySharpOf
    rw [ite_eq_right hxB, h4 x fun h => hx (Finset.mem_union_right _ h), hbox.y0_eq x hxQ]

/-- **Outcome at an eligible component `B`.** -/
theorem clearing_outcome (hC : 0 ≤ C) (hJ : s.val + 1 ≤ H.J_clear) {B : Finset (Torus3D H.L)}
    (hB : B ∈ eligibleSmallComponents ((pre ω s).nextState E)
      (clearingRConn ((pre ω s).nextState E).t)) (hU : E ∉ node ω s (compAnchor B)) :
    ∃ ctx ∈ heatInputs pre node B0 s (compAnchor B) ω, ∃ a : Addr ctx,
      E ∈ Ioo ctx.D.E_lo ctx.D.E_hi ∧ BoxOfState P H ((pre ω s).nextState E) B ctx.D.inp ∧
      (richRun ctx a ctx.N (reps ctx ω)).status ≠ .deadBranch ∧
      group (richRun ctx a ctx.N (reps ctx ω)) = B ∪ (richRun ctx a ctx.N (reps ctx ω)).T_ext ∧
      (∀ x ∈ group (richRun ctx a ctx.N (reps ctx ω)),
        ctx.ySharpOf (richRun ctx a ctx.N (reps ctx ω)).yCur x =
          ((P.σ * Anderson3D.signVal (fullOmegaTrueSign ω x) : ℝ) : ℂ)) ∧
      (∀ x ∈ ctx.D.inp.Q, x ∉ group (richRun ctx a ctx.N (reps ctx ω)) →
        ctx.ySharpOf (richRun ctx a ctx.N (reps ctx ω)).yCur x =
          ((pre ω s).nextState E).storedDiag x) ∧
      ((Accept C (richRun ctx a ctx.N (reps ctx ω)) ∧
          runDec pre node B0 C ω s E (compAnchor B) =
            ⟨group (richRun ctx a ctx.N (reps ctx ω)), ∅⟩ ∧
          HeatClearingSuccessBounds H.L ctx.D.inp (richRun ctx a ctx.N (reps ctx ω)).T_ext
            (extChange (richRun ctx a ctx.N (reps ctx ω)) E)
            (coreChange (richRun ctx a ctx.N (reps ctx ω)) E) (cOut P C)) ∨
        (¬ Accept C (richRun ctx a ctx.N (reps ctx ω)) ∧
          runDec pre node B0 C ω s E (compAnchor B) =
            ⟨∅, group (richRun ctx a ctx.N (reps ctx ω))⟩)) := by
  obtain ⟨ctx, h1, hBeq⟩ := acts hrep hok hE hF hlam hsmall hJ hB hU
  obtain ⟨hmem, hEin, _, _, hbox, hcore⟩ := owner hrep hok hE hF hU h1
  obtain ⟨hdead, _, hex⟩ := followed_spec (reps ctx ω) hEin
  obtain ⟨_, lo, hi, _, hloc⟩ := (mem_heatInputs pre node B0).mp hmem
  have hc := isLocalCtx_of_mem hloc
  obtain ⟨hv1, hv2⟩ := installed_values (ω := ω) (heatAddr ctx (reps ctx ω) E) hbox hc.inp.tf_eq hcore
  refine ⟨ctx, hmem, heatAddr ctx (reps ctx ω) E, hEin, hBeq ▸ hbox, hdead,
    by unfold group; rw [hBeq], hv1, hv2, ?_⟩
  have hdec : runDec pre node B0 C ω s E (compAnchor B) = ctxDec C ctx (reps ctx ω) E := decAt_eq h1 E
  rw [hdec]
  by_cases hA : Accept C (heatFinal ctx (reps ctx ω) E)
  · refine Or.inl ⟨hA, ctxDec_accept hA, ?_⟩
    have h := completed_exit_success (richRun_invariant ctx _ _ _) hA.done hA.card (by linarith only [hC]) (hA.bounds.bounds hC)
      (hex hA.done)
    have hcD : ctx.D.c_D = heatEntryCD P := hc.consts.1
    rw [hcD] at h
    exact h
  · exact Or.inr ⟨hA, ctxDec_reject hA⟩

omit hlam hsmall in
/-- **A nonempty decision belongs to an eligible component**, with its exterior sites near it. -/
theorem decAt_owner {y : Torus3D H.L} (hU : E ∉ node ω s y)
    (hne : ((runDec pre node B0 C ω s E y).V ∪ (runDec pre node B0 C ω s E y).F).Nonempty) :
    ∃ B ∈ eligibleSmallComponents ((pre ω s).nextState E) (clearingRConn ((pre ω s).nextState E).t),
      y = compAnchor B ∧ ∃ T : Finset (Torus3D H.L), Disjoint T B ∧
        ((T.card : ℝ) ≤ ((pre ω s).nextState E).t ^ (-(1 + ehPar))) ∧
        (∀ x ∈ T, ∃ b ∈ B, (torusL1Dist H.L x b : ℝ) ≤ ((pre ω s).nextState E).t ^ (-4 : ℝ)) ∧
        (runDec pre node B0 C ω s E y = ⟨B ∪ T, ∅⟩ ∨ runDec pre node B0 C ω s E y = ⟨∅, B ∪ T⟩) := by
  classical
  rcases decCtxs_cases P H B0 s y ω (recFull ((pre ω s).nextState E)) (inCell node ω s y E) with
    ⟨_, h1⟩ | ⟨_, ctx, h1, _⟩
  · have h2 : runDec pre node B0 C ω s E y = ⟨∅, ∅⟩ := decAt_empty h1 E
    rw [h2] at hne; simp at hne
  · obtain ⟨_, _, hel, hy, hbox, _⟩ := owner hrep hok hE hF hU h1
    have hinv := richRun_invariant ctx (heatAddr ctx (reps ctx ω) E) ctx.N (reps ctx ω)
    refine ⟨_, hel, hy, (heatFinal ctx (reps ctx ω) E).T_ext, ?_, ?_, ?_, ?_⟩
    · exact Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (hinv.hT_sub hx)).2
    · rw [← hbox.t_eq]; exact hinv.hT_card
    · rw [← hbox.t_eq]; exact hinv.hT_loc
    · have hdec : runDec pre node B0 C ω s E y = ctxDec C ctx (reps ctx ω) E := decAt_eq h1 E
      rw [hdec]
      by_cases hA : Accept C (heatFinal ctx (reps ctx ω) E)
      · exact Or.inl (ctxDec_accept hA)
      · exact Or.inr (ctxDec_reject hA)

omit hlam hsmall in
/-- The decision at the anchor of an eligible component, if not empty, is that of the component. -/
lemma decAt_eligible {B : Finset (Torus3D H.L)}
    (hB : B ∈ eligibleSmallComponents ((pre ω s).nextState E)
      (clearingRConn ((pre ω s).nextState E).t)) (hU : E ∉ node ω s (compAnchor B))
    (hne : ((runDec pre node B0 C ω s E (compAnchor B)).V ∪
      (runDec pre node B0 C ω s E (compAnchor B)).F).Nonempty) :
    ∃ T : Finset (Torus3D H.L), Disjoint T B ∧
      ((T.card : ℝ) ≤ ((pre ω s).nextState E).t ^ (-(1 + ehPar))) ∧
      (∀ x ∈ T, ∃ b ∈ B, (torusL1Dist H.L x b : ℝ) ≤ ((pre ω s).nextState E).t ^ (-4 : ℝ)) ∧
      (runDec pre node B0 C ω s E (compAnchor B) = ⟨B ∪ T, ∅⟩ ∨
        runDec pre node B0 C ω s E (compAnchor B) = ⟨∅, B ∪ T⟩) := by
  obtain ⟨B', hB', hy, T, h⟩ := decAt_owner hrep hok hE hF hU hne
  have hc := (Finset.mem_filter.mp hB).1
  have hc' := (Finset.mem_filter.mp hB').1
  obtain rfl : B = B' := comp_unique hc hc' (compAnchor_mem (comp_nonempty hc))
    (hy ▸ compAnchor_mem (comp_nonempty hc'))
  exact ⟨T, h⟩

omit hlam hsmall in
open Classical in
/-- **The installation rule for the decisions of the run.** The only hypothesis on the outcome is that
a component whose decision installs nothing has a birth leaf nearby. -/
def clearingRule (hU : ∀ y, E ∉ node ω s y) {leaf : Torus3D H.L → Prop}
    (hleaf : ∀ B ∈ eligibleSmallComponents ((pre ω s).nextState E)
        (clearingRConn ((pre ω s).nextState E).t),
      (runDec pre node B0 C ω s E (compAnchor B)).V = ∅ →
      ∃ b ∈ B, ∃ y, (torusL1Dist H.L b y : ℝ) ≤ ((pre ω s).nextState E).t ^ (-(8 : ℝ)) ∧ leaf y) :
    GapC.ClearingRule ((pre ω s).nextState E) (runV pre node B0 C ω s E) (runF pre node B0 C ω s E)
      leaf :=
  have key : ∀ B ∈ (eligibleSmallComponents ((pre ω s).nextState E)
      (clearingRConn ((pre ω s).nextState E).t)).filter fun B =>
        (runDec pre node B0 C ω s E (compAnchor B)).V.Nonempty,
      ∃ T : Finset (Torus3D H.L), (runDec pre node B0 C ω s E (compAnchor B)).V \ B = T ∧
        (runDec pre node B0 C ω s E (compAnchor B)).V = B ∪ T ∧
        ((T.card : ℝ) ≤ ((pre ω s).nextState E).t ^ (-(1 + ehPar))) ∧
        ∀ x ∈ T, ∃ b ∈ B, (torusL1Dist H.L x b : ℝ) ≤ ((pre ω s).nextState E).t ^ (-4 : ℝ) := by
    intro B hB
    obtain ⟨hB, hne⟩ := Finset.mem_filter.mp hB
    obtain ⟨T, h1, h2, h3, h4 | h4⟩ := decAt_eligible hrep hok hE hF hB (hU _)
      (hne.mono Finset.subset_union_left)
    · refine ⟨T, ?_, by rw [h4], h2, h3⟩
      rw [h4]; exact Finset.union_sdiff_cancel_left h1.symm
    · rw [h4] at hne; simp at hne
  { Succ := (eligibleSmallComponents ((pre ω s).nextState E)
      (clearingRConn ((pre ω s).nextState E).t)).filter fun B =>
        (runDec pre node B0 C ω s E (compAnchor B)).V.Nonempty
    T_ext := fun B => (runDec pre node B0 C ω s E (compAnchor B)).V \ B
    succ_sub := Finset.filter_subset _ _
    ext_count := fun B hB => by
      obtain ⟨T, h1, _, h3, _⟩ := key B hB
      rw [h1]; exact h3
    ext_loc := fun B hB => by
      obtain ⟨T, h1, _, _, h4⟩ := key B hB
      rw [h1]; exact h4
    install := fun v => by
      unfold runV
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨y, _, hv⟩
        obtain ⟨B, hB, rfl, _⟩ := decAt_owner hrep hok hE hF (hU y)
          ⟨v, Finset.mem_union_left _ hv⟩
        refine ⟨B, Finset.mem_filter.mpr ⟨hB, v, hv⟩, ?_⟩
        by_cases hvB : v ∈ B
        · exact Or.inl hvB
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hv, hvB⟩)
      · rintro ⟨B, hB, hv⟩
        refine ⟨compAnchor B, Finset.mem_univ _, ?_⟩
        obtain ⟨T, _, h2, _⟩ := key B hB
        rcases hv with hv | hv
        · rw [h2]; exact Finset.mem_union_left _ hv
        · exact (Finset.mem_sdiff.mp hv).1
    fail_near := fun x hx => by
      unfold runF at hx
      obtain ⟨y, _, hv⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨B, hB, rfl, T, _, _, h3, h4⟩ := decAt_owner hrep hok hE hF (hU y)
        ⟨x, Finset.mem_union_right _ hv⟩
      rcases h4 with h4 | h4
      · rw [h4] at hv; simp at hv
      · have hv' : x ∈ B ∪ T := by rw [h4] at hv; exact hv
        rcases Finset.mem_union.mp hv' with hxB | hxT
        · obtain ⟨x₀, _, hx₁⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
          exact Or.inl (pendComp_subset _ _ _ (hx₁ ▸ hxB))
        · refine Or.inr ⟨B, hB, fun hS => ?_, h3 x hxT⟩
          have h5 := (Finset.mem_filter.mp hS).2
          rw [h4] at h5; simp at h5
    fail_leaf := fun B hB hS => hleaf B hB (by
      by_contra hne
      exact hS (Finset.mem_filter.mpr ⟨hB, Finset.nonempty_iff_ne_empty.mpr hne⟩)) }

end Run

end

end Anderson3D.GapBIn
