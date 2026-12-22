import Anderson3D.GapCGlueClear
import Anderson3D.GapCGeoConcrete

/-!
# Part C glue: the clearing rule on the run

* `spatial_leaf` : a heat run of the replay inputs which stops spatially has a late count alarm within
  `t^{-8}` of its component;
* `clearing_leaf` : an eligible component whose decision installs nothing has a birth leaf within
  `t^{-8}`, if every other failure of the test is a numerical failure of the inputs (`OtherFails`);
* `runClearingRule_of_dec` : `RunClearingRule` for commit data which install `clrV` and fail `clrF`.
-/

namespace Anderson3D.GapCGlue

open Set
open Anderson3D
open Anderson3D.StageState
open Anderson3D.StageTrans
open Anderson3D.AdaptiveHeat
open Anderson3D.HeatExec
open Anderson3D.ResetGeom
open Anderson3D.Multiscale
open Anderson3D.GapB
open Anderson3D.GapBIn
open Anderson3D.GapC (RepairedStageReplayInputs)
open AndersonTools
open AndersonTools.Freedman

noncomputable section

set_option linter.unusedSectionVars false

variable {P : ScaleParams} {H : HorizonConfig P}

section Leaf

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    {privSite : PrivCoord → Torus3D H.L}
    {pre : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
      StageTransitionOutput P H (fullOmegaTrueSign ω) s.val}
    {node : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ}
    (hrep : PostSweepReplay P H PrivCoord PrivVal privSite pre node) {B0 : ℕ} {C : ℝ}
    (hok : ∀ s : Fin H.m, s.val + 1 ≤ H.J_clear → HeatEntryClockOK P (H.clock (s.val + 1)))

include hrep hok

/-- Along the run the stored exterior values are the reports of stage `s + 1`. -/
lemma heatInputs_rep {s : Fin H.m} {y : Torus3D H.L} {ω : FullOmega H.L H.m PrivCoord PrivVal}
    {ctx : HeatExecCtx H.L} (hctx : ctx ∈ heatInputs pre node B0 s y ω) {x : Torus3D H.L}
    (hx : x ∈ ctx.D.extCoords) :
    stageReportAt P.σ P.q H.m (fullOmegaTrueSign ω x) (fun i => ω (.inr (.inl (x, i))))
      (s.val + 1) = ctx.D.inp.b_ext x := by
  obtain ⟨_, hcoup⟩ := heatInputs_ext hrep hok hctx
  obtain ⟨hcell, hs⟩ := heatInputs_sound hrep hok hctx
  have hJ := ((mem_heatInputs pre node B0).mp hctx).1
  obtain ⟨E, hE, hF⟩ := (Ioo_infinite hcell.bounds.2.1).exists_notMem_finset (pre ω s).stageCuts
  have h := hcoup E hE hF x hx
  rw [(hs E hE hF).2.2.1.b_eq x (ctx.D.inp.hA0_sub_Q
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1)]
  exact (hrep.report ω s hJ E (hcell.sub hE) hF x h.1 h.2).symm

/-- **A spatial stop has a count alarm near the component.** -/
theorem spatial_leaf (hBR : BPar ≤ B0) {Cχ : ℝ} (hCχ : 10 ≤ Cχ) (h4 : H.clock 0 ≤ 1 / 4)
    {s : Fin H.m} {y : Torus3D H.L} {ω : FullOmega H.L H.m PrivCoord PrivVal}
    {ctx : HeatExecCtx H.L} (hctx : ctx ∈ heatInputs pre node B0 s y ω) (a : Addr ctx) (k : ℕ)
    (h : (richRun ctx a k (reps ctx ω)).status = .spatialFail) :
    ∃ b ∈ ctx.D.inp.B, ∃ z, (torusL1Dist H.L b z : ℝ) ≤ H.clock (s.val + 1) ^ (-(8 : ℝ)) ∧
      (H.clock (s.val + 1) ^ aPar < H.lam ∧
        fullOmegaFlips ω ∈ spatialCountAlarmFlipEvent H.L H.m (s.val + 1)
          (Nat.ceil (Cχ * H.clock (s.val + 1) ^ (-chiPar))) z) := by
  classical
  obtain ⟨_, lo, hi, _, hloc⟩ := (mem_heatInputs pre node B0).mp hctx
  have hc := (isLocalCtx_of_mem hloc).inp
  obtain ⟨hlate, z, _, S, hcard, hS⟩ := spatialFail_witness a (reps ctx ω) k h
  rw [hc.t_eq] at hlate hS
  rw [hc.lam_eq] at hlate
  rw [hc.B0_eq] at hcard
  set t := H.clock (s.val + 1) with ht
  have ht0 : 0 < t := H.clock_pos _
  have ht4 : t ≤ 1 / 4 := (GapC.clock_le_zero H _).trans h4
  have hχ : t ^ (-chiPar) ≤ t ^ (-4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ht0 (by linarith) (by unfold chiPar; norm_num)
  have hq : 0 < t ^ (-chiPar) := Real.rpow_pos_of_pos ht0 _
  have hq4 : 0 < t ^ (-4 : ℝ) := Real.rpow_pos_of_pos ht0 _
  have h8 : 11 * t ^ (-4 : ℝ) ≤ t ^ (-(8 : ℝ)) := by
    have e : t ^ (-(8 : ℝ)) = t ^ (-4 : ℝ) * t ^ (-4 : ℝ) := by
      rw [← Real.rpow_add ht0]; norm_num
    have e2 : (256 : ℝ) ≤ t ^ (-4 : ℝ) := by
      have h1 : ((1 / 4 : ℝ)) ^ (-4 : ℝ) ≤ t ^ (-4 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos ht0 ht4 (by norm_num)
      refine le_trans (le_of_eq ?_) h1
      rw [show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
    rw [e]; nlinarith
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard)
  obtain ⟨hw1, _, b, hb, hw2⟩ := hS w hw
  refine ⟨b, hb, z, ?_, hlate, ?_⟩
  · have h1 : (torusL1Dist H.L b z : ℝ) ≤ torusL1Dist H.L b w.1 + torusL1Dist H.L w.1 z := by
      exact_mod_cast torusL1Dist_triangle H.L b w.1 z
    rw [torusL1Dist_comm H.L b w.1] at h1
    linarith
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h1 : BPar + 1 ≤ (S.image Subtype.val).card := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective]; omega
    refine h1.trans (Finset.card_le_card fun x hx => ?_)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨g1, g2, _⟩ := hS w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have g3 : (torusL1Dist H.L z w.1 : ℝ) ≤ Cχ * t ^ (-chiPar) := by
        rw [torusL1Dist_comm H.L z w.1]
        exact g1.trans (mul_le_mul_of_nonneg_right hCχ hq.le)
      exact_mod_cast g3.trans (Nat.le_ceil _)
    · refine flipTail_of_reversal (P := P) (Nat.succ_ne_zero _) ?_
      rw [heatInputs_rep hrep hok hctx w.2]
      exact g2

omit hrep hok in
/-- **Named input**: a followed run of the inputs at `(s, y)` which does not stop spatially and is not
accepted is a numerical failure at `(s, y)`. -/
def OtherFails (pre : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
      StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (node : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ) (B0 : ℕ) (C : ℝ)
    (Num : Fin H.m → Torus3D H.L → Finset (FullOmega H.L H.m PrivCoord PrivVal)) : Prop :=
  ∀ ω s y, ∀ ctx ∈ heatInputs pre node B0 s y ω, ∀ a : Addr ctx,
    (richRun ctx a ctx.N (reps ctx ω)).status ≠ .deadBranch →
    (richRun ctx a ctx.N (reps ctx ω)).status ≠ .spatialFail →
    ¬ Accept C (richRun ctx a ctx.N (reps ctx ω)) → ω ∈ Num s y

/-- **Birth leaf of a component which is not installed.** -/
theorem clearing_leaf (hC : 0 ≤ C) (hlam : H.lam ≤ (heatConstsOf P B0).lamStar)
    (hsmall : H.clock 0 ≤ (heatConstsOf P B0).tStar) (hBR : BPar ≤ B0) {Cχ : ℝ} (hCχ : 10 ≤ Cχ)
    (h4 : H.clock 0 ≤ 1 / 4)
    {Num : Fin H.m → Torus3D H.L → Finset (FullOmega H.L H.m PrivCoord PrivVal)}
    (hnum : OtherFails pre node B0 C Num) {s : Fin H.m} (hJ : s.val + 1 ≤ H.J_clear)
    {ω : FullOmega H.L H.m PrivCoord PrivVal} {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hF : E ∉ (pre ω s).stageCuts) {B : Finset (Torus3D H.L)}
    (hB : B ∈ eligibleSmallComponents ((pre ω s).nextState E)
      (clearingRConn ((pre ω s).nextState E).t)) (hU : E ∉ node ω s (compAnchor B))
    (hV : (runDec pre node B0 C ω s E (compAnchor B)).V = ∅) :
    ∃ b ∈ B, ∃ z, (torusL1Dist H.L b z : ℝ) ≤ ((pre ω s).nextState E).t ^ (-(8 : ℝ)) ∧
      (ω ∈ Num s z ∨ (H.clock (s.val + 1) ^ aPar < H.lam ∧
        fullOmegaFlips ω ∈ spatialCountAlarmFlipEvent H.L H.m (s.val + 1)
          (Nat.ceil (Cχ * H.clock (s.val + 1) ^ (-chiPar))) z)) := by
  obtain ⟨hst, hleg⟩ := (pre ω s).legal_next E hE hF
  have ht : ((pre ω s).nextState E).t = H.clock (s.val + 1) := by rw [hleg.t_eq, hst]
  have hyB : compAnchor B ∈ B := compAnchor_mem (comp_nonempty (Finset.mem_filter.mp hB).1)
  obtain ⟨ctx, hctx, a, _, hbox, hdead, hgr, _, _, hout⟩ :=
    clearing_outcome hrep hok hE hF hlam hsmall hC hJ hB hU
  rcases hout with ⟨_, hd, _⟩ | ⟨hA, _⟩
  · rw [hd, hgr] at hV
    exact absurd (Finset.mem_union_left _ hyB) (hV ▸ Finset.notMem_empty _)
  · by_cases hsp : (richRun ctx a ctx.N (reps ctx ω)).status = .spatialFail
    · obtain ⟨b, hb, z, h1, h2⟩ := spatial_leaf hrep hok hBR hCχ h4 hctx a _ hsp
      rw [hbox.B_eq] at hb
      exact ⟨b, hb, z, ht ▸ h1, Or.inr h2⟩
    · refine ⟨_, hyB, compAnchor B, ?_, Or.inl (hnum ω s _ ctx hctx a hdead hsp hA)⟩
      rw [torusL1Dist_self, Nat.cast_zero, ht]; exact Real.rpow_nonneg (H.clock_pos _).le _

end Leaf

/-! ## The rule on the run -/

section Run

variable {S0 : Stage0StartData P H} {J : RepairedStageReplayInputs P H}

/-- The outputs of the run's sweeps, as a family. -/
def runPre (S0 : Stage0StartData P H) (J : RepairedStageReplayInputs P H)
    (ω : FullOmega H.L H.m J.PrivCoord J.PrivVal) (s : Fin H.m) :
    StageTransitionOutput P H (fullOmegaTrueSign ω) s.val := GapC.runSweepOut P H S0 J ω s.val s.isLt

/-- **`RunClearingRule` for commit data which install `clrV` and fail `clrF`.** -/
def runClearingRule_of_dec (R : GapC.RunCommitData P H S0 J)
    {node : FullOmega H.L H.m J.PrivCoord J.PrivVal → Fin H.m → Torus3D H.L → Finset ℝ}
    (hrep : PostSweepReplay P H J.PrivCoord J.PrivVal J.privSite (runPre S0 J) node) {B0 : ℕ} {C : ℝ}
    (hok : ∀ s : Fin H.m, s.val + 1 ≤ H.J_clear → HeatEntryClockOK P (H.clock (s.val + 1)))
    (hC : 0 ≤ C) (hlam : H.lam ≤ (heatConstsOf P B0).lamStar)
    (hsmall : H.clock 0 ≤ (heatConstsOf P B0).tStar) (hBR : BPar ≤ B0) (hCχ : 10 ≤ J.sw.C_chi)
    (h4 : H.clock 0 ≤ 1 / 4) (hnum : OtherFails (runPre S0 J) node B0 C J.ht.heatNumFail)
    (hcuts : ∀ (ω : FullOmega H.L H.m J.PrivCoord J.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) hcl,
      clrCuts (runPre S0 J ω ⟨k, Nat.lt_of_succ_le hk⟩) (node ω ⟨k, Nat.lt_of_succ_le hk⟩) B0 ⊆
        (R.D ω k hk hcl).stageCuts)
    (hV : ∀ (ω : FullOmega H.L H.m J.PrivCoord J.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) hcl,
      (R.D ω k hk hcl).V_del = clrV (runPre S0 J ω ⟨k, Nat.lt_of_succ_le hk⟩)
        (node ω ⟨k, Nat.lt_of_succ_le hk⟩) B0 C (R.D ω k hk hcl).stageCuts)
    (hF : ∀ (ω : FullOmega H.L H.m J.PrivCoord J.PrivVal) (k : ℕ) (hk : k + 1 ≤ H.m) hcl,
      (R.D ω k hk hcl).failPending = clrF (runPre S0 J ω ⟨k, Nat.lt_of_succ_le hk⟩)
        (node ω ⟨k, Nat.lt_of_succ_le hk⟩) B0 C (R.D ω k hk hcl).stageCuts) :
    GapC.RunClearingRule R := fun ω k hk hcl E hE hnc => Classical.choice (by
  set s : Fin H.m := ⟨k, Nat.lt_of_succ_le hk⟩ with hs
  have hsub := hcuts ω k hk hcl
  rw [hV, hF]
  refine clrRule (pre := runPre S0 J ω s) (hok s hcl) hE (hrep.cell_const ω s hcl) hsub hnc ?_
  intro B hB hVe
  obtain ⟨b, hb, z, h1, h2⟩ := clearing_leaf hrep hok hC hlam hsmall hBR hCχ h4 hnum (s := s) hcl hE
    (fun h => hnc (hsub (stageCuts_sub_clrCuts h))) hB
    (fun h => hnc (hsub (node_sub_clrCuts _ h))) hVe
  exact ⟨b, hb, z, h1, Or.inr h2⟩)

end Run

end

end Anderson3D.GapCGlue
