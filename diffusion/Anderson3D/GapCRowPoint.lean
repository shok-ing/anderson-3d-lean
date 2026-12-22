import Anderson3D.GapCRowRun

/-!
# Part C, rows after a commit, part 11: `CommitRows` for a single sweep output

The local heat facts of an installed component use only facts about the one output `pre` at the one
sample: its energy label (`FamRegular.energy`, part of every buffered output) and, to pass from the
representative of a cell to `E`, that the records are constant on the node cells (`RecConst`). The
nonlocal clauses of `PostSweepReplay` are not used, and no decision has to exist at an eligible
component which is not installed.

* `rule_of_dec` : the installation rule of the decisions, with its exterior sites.
* `groupHeat_of_dec` : `GroupHeat` for an installed component.
* `commitRows_of_pre` : `CommitRows` for `V = clrV`, `F = clrF`.
-/

namespace Anderson3D.GapCRow

open Set
open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.AdaptiveHeat
open Anderson3D.SweepReset
open Anderson3D.HeatExec Anderson3D.ResetGeom Anderson3D.Multiscale Anderson3D.GapB Anderson3D.GapBIn
open Anderson3D.GapCGlue Anderson3D.GapALegal Anderson3D.GapCLegal
open AndersonTools AndersonTools.Freedman

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m}
  {pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val}
  {node : Torus3D H.L → Finset ℝ} {B0 : ℕ} {C : ℝ}
  (hok : HeatEntryClockOK P (H.clock (s.val + 1))) {E : ℝ} (hE : E ∈ Ioo P.u P.v)
  (hF : E ∉ pre.stageCuts)

include hok hE hF

open Classical in
/-- The installation rule of the decisions at `E`, with its exterior sites. -/
theorem rule_of_dec :
    ∃ Q : GapC.ClearingRule (pre.nextState E)
      (Finset.univ.biUnion fun y => (clrDec pre node B0 C E y).V)
      (Finset.univ.biUnion fun y => (clrDec pre node B0 C E y).F) (fun _ => True),
      ∀ B ∈ Q.Succ, (clrDec pre node B0 C E (compAnchor B)).V.Nonempty ∧
        Q.T_ext B = (clrDec pre node B0 C E (compAnchor B)).V \ B := by
  have key : ∀ B ∈ (eligibleSmallComponents (pre.nextState E)
      (clearingRConn (pre.nextState E).t)).filter fun B =>
        (clrDec pre node B0 C E (compAnchor B)).V.Nonempty,
      ∃ T : Finset (Torus3D H.L), (clrDec pre node B0 C E (compAnchor B)).V \ B = T ∧
        (clrDec pre node B0 C E (compAnchor B)).V = B ∪ T ∧
        ((T.card : ℝ) ≤ (pre.nextState E).t ^ (-(1 + ehPar))) ∧
        ∀ x ∈ T, ∃ b ∈ B, (torusL1Dist H.L x b : ℝ) ≤ (pre.nextState E).t ^ (-4 : ℝ) := by
    intro B hB
    obtain ⟨hB, hne⟩ := Finset.mem_filter.mp hB
    obtain ⟨B', hB', hy, T, h1, h2, h3, h4⟩ := clrDec_owner hok hE hF
      (hne.mono Finset.subset_union_left)
    have hc := (Finset.mem_filter.mp hB).1
    have hc' := (Finset.mem_filter.mp hB').1
    obtain rfl : B = B' := comp_unique hc hc' (compAnchor_mem (comp_nonempty hc))
      (hy ▸ compAnchor_mem (comp_nonempty hc'))
    rcases h4 with h4 | h4
    · refine ⟨T, ?_, by rw [h4], h2, h3⟩
      rw [h4]; exact Finset.union_sdiff_cancel_left h1.symm
    · rw [h4] at hne; simp at hne
  exact ⟨{
    Succ := (eligibleSmallComponents (pre.nextState E)
      (clearingRConn (pre.nextState E).t)).filter fun B =>
        (clrDec pre node B0 C E (compAnchor B)).V.Nonempty
    T_ext := fun B => (clrDec pre node B0 C E (compAnchor B)).V \ B
    succ_sub := Finset.filter_subset _ _
    ext_count := fun B hB => by
      obtain ⟨T, h1, _, h3, _⟩ := key B hB
      rw [h1]; exact h3
    ext_loc := fun B hB => by
      obtain ⟨T, h1, _, _, h4⟩ := key B hB
      rw [h1]; exact h4
    install := fun v => by
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨y, _, hv⟩
        obtain ⟨B, hB, rfl, _⟩ := clrDec_owner hok hE hF ⟨v, Finset.mem_union_left _ hv⟩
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
      obtain ⟨y, _, hv⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨B, hB, rfl, T, _, _, h3, h4⟩ := clrDec_owner hok hE hF ⟨x, Finset.mem_union_right _ hv⟩
      rcases h4 with h4 | h4
      · rw [h4] at hv; simp at hv
      · have hv' : x ∈ B ∪ T := by rw [h4] at hv; exact hv
        rcases Finset.mem_union.mp hv' with hxB | hxT
        · obtain ⟨x₀, _, hx₁⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
          exact Or.inl (pendComp_subset _ _ _ (hx₁ ▸ hxB))
        · refine Or.inr ⟨B, hB, fun hS => ?_, h3 x hxT⟩
          have h5 := (Finset.mem_filter.mp hS).2
          rw [h4] at h5; simp at h5
    fail_leaf := fun B hB _ => ⟨compAnchor B, compAnchor_mem (comp_nonempty (Finset.mem_filter.mp hB).1),
      compAnchor B, by
        rw [torusL1Dist_self, Nat.cast_zero]
        obtain ⟨hst, hleg⟩ := pre.legal_next E hE hF
        rw [hleg.t_eq]; exact Real.rpow_nonneg (H.clock_pos _).le _, trivial⟩ }, fun B hB => ⟨(Finset.mem_filter.mp hB).2, rfl⟩⟩

/-- **The local heat facts of an installed component**, from the decision at its anchor. -/
theorem groupHeat_of_dec (hEE : (pre.nextState E).E = E) (hC : 0 ≤ C) (hU : ∀ y, E ∉ node y)
    {V F : Finset (Torus3D H.L)} {leaf : Torus3D H.L → Prop}
    (Q : GapC.ClearingRule (pre.nextState E) V F leaf)
    (hdec : ∀ B ∈ Q.Succ, (clrDec pre node B0 C E (compAnchor B)).V.Nonempty ∧
      Q.T_ext B = (clrDec pre node B0 C E (compAnchor B)).V \ B)
    (hmet : ∀ x y : Torus3D H.L,
      (torusL1Dist H.L x y : ℝ) / 2 - P.C_met * (pre.nextState E).t ^ (-(103 / 100 : ℝ)) ≤
        collapsedDist H.L (pre.nextState E).terminalSet x y)
    {B : Finset (Torus3D H.L)} (hB : B ∈ Q.Succ) :
    ∃ (inp : HeatBoxInput H.L) (ΔG DG : Matrix (Torus3D H.L) (Torus3D H.L) ℂ),
      GroupHeat (pre.nextState E)
        (applySimultaneousCommit (pre.nextState E) P.σ (fullOmegaTrueSign ω) V F) B
        (Q.T_ext B) (cOut P C) inp ΔG DG := by
  classical
  obtain ⟨hst, hleg⟩ := pre.legal_next E hE hF
  have htc : (pre.nextState E).t = H.clock (s.val + 1) := by rw [hleg.t_eq, hst]
  have ht : 0 < (pre.nextState E).t := htc ▸ H.clock_pos _
  have hent : HeatEntryClockOK P (pre.nextState E).t := htc ▸ hok
  obtain ⟨hne, hT⟩ := hdec B hB
  rcases decCtxs_cases P H B0 s (compAnchor B) ω (recFull (pre.nextState E))
      {e | Replay.sameCell (node (compAnchor B)) E e} with ⟨_, h1⟩ | ⟨hd, ctx, h1, hc⟩
  · have h2 : clrDec pre node B0 C E (compAnchor B) = ⟨∅, ∅⟩ := decAt_empty h1 E
    rw [h2] at hne; simp at hne
  have h0 := hc.inp
  have hp := hc.pend
  have hsm := hc.small
  have ha := hd.2.1
  rw [cutRec_recFull] at h0 hp hsm ha
  obtain ⟨hel, hbox, _⟩ := box_of_records hleg hst hok hp hsm h0
  have hBi := h0.B_eq
  rw [← hbox.B_eq] at hel hbox
  have hBeq : ctx.D.inp.B = B := by
    have hc1 := (Finset.mem_filter.mp (Q.succ_sub hB)).1
    have hc2 := (Finset.mem_filter.mp hel).1
    have ha' : compAnchor B = compAnchor ctx.D.inp.B := by rw [hBi]; exact ha
    exact comp_unique hc2 hc1 (ha' ▸ compAnchor_mem (comp_nonempty hc2))
      (compAnchor_mem (comp_nonempty hc1))
  have hcore : ∀ b ∈ ctx.D.inp.B,
      ctx.D.y_core_fin b = P.σ * Anderson3D.signVal (fullOmegaTrueSign ω b) := fun b hb => by
    rw [hc.core]; unfold coreVals; rw [ite_eq_left (hc.inp.B_eq ▸ hb)]
  have hEin : E ∈ Ioo ctx.D.E_lo ctx.D.E_hi := by
    rw [hc.lo_eq, hc.hi_eq]; exact (cell_of_sameCell hE (hU _)).2
  obtain ⟨-, -, hex⟩ := followed_spec (reps ctx ω) hEin
  obtain ⟨hv1, hv2⟩ := installed_values (ω := ω) (heatAddr ctx (reps ctx ω) E) hbox hc.inp.tf_eq hcore
  have hdE : clrDec pre node B0 C E (compAnchor B) = ctxDec C ctx (reps ctx ω) E := decAt_eq h1 E
  by_cases hA : Accept C (heatFinal ctx (reps ctx ω) E)
  swap
  · rw [hdE, ctxDec_reject hA] at hne; simp at hne
  have hsucc := completed_exit_success (richRun_invariant ctx _ _ _) hA.done hA.card (by linarith only [hC]) (hA.bounds.bounds hC)
    (hex hA.done)
  rw [hc.consts.1] at hsucc
  have hd' := hdE.trans (ctxDec_accept hA)
  set r := richRun ctx (heatAddr ctx (reps ctx ω) E) ctx.N (reps ctx ω) with hr
  have hgr : group r = B ∪ r.T_ext := by unfold group; rw [hBeq]
  have hinv := richRun_invariant ctx (heatAddr ctx (reps ctx ω) E) ctx.N (reps ctx ω)
  rw [hBeq] at hbox
  have hdisj : Disjoint B r.T_ext := Finset.disjoint_right.mpr fun x hx => by
    have h := (Finset.mem_sdiff.mp (hinv.hT_sub hx)).2
    rwa [hBeq] at h
  have hTr : Q.T_ext B = r.T_ext := by
    rw [hT, hd']
    change group r \ B = _
    rw [hgr]; exact Finset.union_sdiff_cancel_left hdisj
  have hgT : group r = B ∪ Q.T_ext B := by rw [hTr]; exact hgr
  have hinV : ∀ v ∈ B ∪ Q.T_ext B, v ∈ V := fun v hv =>
    (Q.install v).2 ⟨B, hB, Finset.mem_union.1 hv⟩
  refine ⟨ctx.D.inp, extChange r E, coreChange r E,
    { t_eq := hbox.t_eq
      B_eq := hbox.B_eq
      A0_eq := by rw [hbox.A0_eq, hbox.Q_eq]
      change := fun i hi j hj => ?_
      success := by rw [hTr]; exact hsucc }⟩
  rw [hTr] at hi hj
  have hi' : i ∈ survivors r := hi
  have hj' : j ∈ survivors r := hj
  rw [extChange_add_coreChange r E hi' hj', hEE, ← hbox.Q_eq]
  have hpost : cutExt ctx.D.inp.Q
      (applySimultaneousCommit (pre.nextState E) P.σ (fullOmegaTrueSign ω) V F).storedDiag E =
      cutExt ctx.D.inp.Q (ctx.ySharpOf r.yCur) E := by
    refine cutExt_congr fun x hx => ?_
    by_cases hxg : x ∈ group r
    · rw [hv1 x hxg]
      have hxV : x ∈ V := hinV x (hgT ▸ hxg)
      unfold GlobalStageState.storedDiag
      simp only [applySimultaneousCommit, hxV, ↓reduceIte]
    · have hxV : x ∉ V := fun h => hxg (by
        rw [hgT]; exact installed_in_box Q ht hent hmet hB h (hbox.Q_eq ▸ hx))
      rw [commit_storedDiag (pre.nextState E) P.σ (fullOmegaTrueSign ω) V F hxV, hv2 x hx hxg]
  have hent' : cutExt ctx.D.inp.Q (pre.nextState E).storedDiag E = cutExt ctx.D.inp.Q ctx.D.inp.y0 E :=
    cutExt_congr fun x hx => (hbox.y0_eq x hx).symm
  rw [hpost, hent']
  have hiQ := survivors_sub_Q r hi'
  have hjQ := survivors_sub_Q r hj'
  unfold cutExt
  rw [dite_eq_left ⟨hiQ, hjQ⟩, dite_eq_left ⟨hiQ, hjQ⟩]
  rfl

omit hF in
/-- **`CommitRows` for one sweep output**, for the installed and failed sets of the glue, off the cuts
`U`. -/
theorem commitRows_of_pre (hEE : (pre.nextState E).E = E) (hrc : RecConst pre node) {U : Finset ℝ}
    (hsub : clrCuts pre node B0 ⊆ U) (hEU : E ∉ U) (hC : 0 ≤ C)
    (hS : RowSmall P (H.clock (s.val + 1))) (hT : RowTail P (H.clock (s.val + 1)))
    (hmet : ∀ x y : Torus3D H.L,
      (torusL1Dist H.L x y : ℝ) / 2 - P.C_met * H.clock (s.val + 1) ^ (-(103 / 100 : ℝ)) ≤
        collapsedDist H.L (applySimultaneousCommit (pre.nextState E) P.σ (fullOmegaTrueSign ω)
          (clrV pre node B0 C U E) (clrF pre node B0 C U E)).terminalSet x y) :
    Nonempty (CommitRows P H (fullOmegaTrueSign ω) (pre.nextState E)
      (clrV pre node B0 C U E) (clrF pre node B0 C U E) (fun _ => True) (cOut P C)) := by
  classical
  have hF : E ∉ pre.stageCuts := fun h => hEU (hsub (stageCuts_sub_clrCuts h))
  have hU : ∀ y, E ∉ node y := fun y h => hEU (hsub (node_sub_clrCuts y h))
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  obtain ⟨hst, hleg⟩ := pre.legal_next E hE hF
  have ht : (pre.nextState E).t = H.clock (s.val + 1) := by rw [hleg.t_eq, hst]
  rw [clrV_eq hrc hsub hE hEU, clrF_eq hrc hsub hE hEU] at hmet ⊢
  rw [← ht] at hmet
  obtain ⟨Q, hQ⟩ := rule_of_dec (node := node) (B0 := B0) (C := C) hok hE hF
  have h := fun B (hB : B ∈ Q.Succ) => groupHeat_of_dec hok hE hF hEE hC hU Q hQ (fun x y =>
    (hmet x y).trans (collapsedDist_mono_subset hL3
      (by rw [applySimultaneousCommit_terminalSet]; exact Finset.subset_union_left) x y)) hB
  choose inp ΔG DG hh using h
  exact ⟨{
    leg := hleg
    small := ht ▸ hS
    tail := ht ▸ hT
    size := by rw [ht]; exact lattice_size s.isLt hok
    rule := Q
    met := hmet
    C_out_nn := by
      have : 0 ≤ 2 * (5 / 4 * C) + 8 := by linarith
      exact this.trans (le_max_left _ _)
    inp := fun B => if hB : B ∈ Q.Succ then inp B hB else trivialBox H.L H.κ
    ΔG := fun B => if hB : B ∈ Q.Succ then ΔG B hB else 0
    DG := fun B => if hB : B ∈ Q.Succ then DG B hB else 0
    heat := fun B hB => by simpa only [hB, dite_true] using hh B hB }⟩

end

end Anderson3D.GapCRow
