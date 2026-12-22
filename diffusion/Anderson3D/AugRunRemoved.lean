import Anderson3D.AugRunStage

/-!
# (R8) for the finished run: the density of the sites removed in one stage

The sites that become terminal in the sweep lie in groups of at most `⌈C t^(-3u)⌉` sites at mutual distance at least
`c t^(-6u)`; those removed by the commit lie in groups of at most `⌈2 t^(-1-e)⌉` sites at mutual distance at least
`t^(-8)/2`. Both densities are at most a constant times `t^(3u)`, by sphere packing.

`finR8` : `FinR8 k` for every `k`, with the constant `remC k.q`, a function of the step parameter `q` only.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.SweepReset Anderson3D.GapCLegal
open Anderson3D.GapCRow Anderson3D.GapA.Exec Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open Anderson3D.OrdinaryTile Anderson3D.Multiscale Anderson3D.GapCGlue Anderson3D.GapAReset2
open AndersonTools

noncomputable section

/-- The constant of (R8) as a function of the step parameter. -/
def remC (q : ℝ) : ℝ :=
  2 * GapC.Geo.swCord Freedman.BPar 4096 / GapC.Geo.swSep q + 8

lemma one_le_remC {q : ℝ} (hq : 0 < q) : 1 ≤ remC q := by
  have h1 : 0 ≤ GapC.Geo.swCord Freedman.BPar 4096 := by unfold GapC.Geo.swCord; positivity
  have h2 := GapC.Geo.swSep_pos hq
  have : 0 ≤ 2 * GapC.Geo.swCord Freedman.BPar 4096 / GapC.Geo.swSep q := by positivity
  unfold remC; linarith

section Dens

variable {P : ScaleParams} {H : HorizonConfig P}

/-- Density of the ordinary groups of one stage. -/
lemma ord_density {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c) (j : ℕ) :
    ((GapC.ceilM H (3 * Freedman.uPar) C j : ℕ) : ℝ) / GapC.ordSep H c j ≤
      2 * C / c * H.clock j ^ (3 * Freedman.uPar) := by
  have ht := H.clock_pos j
  have hu : 0 < 3 * Freedman.uPar := by unfold Freedman.uPar; positivity
  have h1 := GapC.ceilM_le_two_mul (H := H) hu hC j
  have h2 : 0 < GapC.ordSep H c j := mul_pos hc (Real.rpow_pos_of_pos ht _)
  rw [div_le_iff₀ h2]
  refine h1.trans (le_of_eq ?_)
  unfold GapC.ordSep
  have h3 : H.clock j ^ (-(3 * Freedman.uPar)) =
      H.clock j ^ (3 * Freedman.uPar) * H.clock j ^ (-(6 * Freedman.uPar)) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  rw [h3]; field_simp

/-- Density of the clearing groups of one stage. -/
lemma clr_density (j : ℕ) :
    ((GapC.ceilM H (1 + Freedman.ehPar) 2 j : ℕ) : ℝ) / GapC.clrSep H (1 / 2) j ≤
      8 * H.clock j ^ (3 * Freedman.uPar) := by
  have ht := H.clock_pos j
  have hu : 0 < 1 + Freedman.ehPar := by unfold Freedman.ehPar; positivity
  have h1 := GapC.ceilM_le_two_mul (H := H) hu (by norm_num : (1 : ℝ) ≤ 2) j
  have h2 : 0 < GapC.clrSep H (1 / 2) j := mul_pos (by norm_num) (Real.rpow_pos_of_pos ht _)
  rw [div_le_iff₀ h2]
  refine h1.trans ?_
  unfold GapC.clrSep
  have h3 : H.clock j ^ (-(1 + Freedman.ehPar)) ≤
      H.clock j ^ (3 * Freedman.uPar) * H.clock j ^ (-(8 : ℝ)) := by
    rw [← Real.rpow_add ht]
    refine Real.rpow_le_rpow_of_exponent_ge ht (H.clock_le_one j) ?_
    unfold Freedman.uPar Freedman.ehPar; norm_num
  nlinarith

/-- Sites covered by separated groups. -/
lemma card_of_cover {L : ℕ} [NeZero L] {M : ℕ} {D x : ℝ} {S : Finset (Torus3D L)}
    {G : Finset (Finset (Torus3D L))} (hG : SepGroups L M D G) (hS : ∀ v ∈ S, ∃ B ∈ G, v ∈ B)
    (hD : 48 ≤ D) (hDL : D ≤ 4 * (L : ℝ)) (hx : (M : ℝ) / D ≤ x) :
    (S.card : ℝ) ≤ x * (L : ℝ) ^ 3 := by
  classical
  have h1 : S ⊆ G.biUnion fun B => B := fun v hv => by
    obtain ⟨B, hB, hvB⟩ := hS v hv
    exact Finset.mem_biUnion.2 ⟨B, hB, hvB⟩
  have h2 : (S.card : ℝ) ≤ ((G.biUnion fun B => B).card : ℝ) := by exact_mod_cast Finset.card_le_card h1
  exact h2.trans ((sepGroups_card hG hD hDL).trans (mul_le_mul_of_nonneg_right hx (by positivity)))

/-- (R8) from the installation groups of one stage: `st` enters, `se` is the end of the sweep, `W` is removed by the
commit and `N` is the next state. -/
theorem removedLe_of_groups {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c) (hNum : InstallNumerics P H (stdScales H C c))
    {n : ℕ} (hn : n + 1 ≤ H.m) {st se N : GlobalStageState H.L} (ht : st.t = H.clock n)
    (hsub : se.activeSet ⊆ st.activeSet)
    (hord : OrdInstall H.L (stdScales H C c) (n + 1) st.terminalSet se.terminalSet) {W : Finset (Torus3D H.L)}
    (hW : W = ∅ ∨ (n + 1 ≤ H.J_clear ∧ ClrInstall H.L (stdScales H C c) (n + 1) W))
    (hN : N.activeSet = se.activeSet \ W) : RemovedLe (2 * C / c + 8) st N := by
  classical
  set x := H.clock n ^ (3 * Freedman.uPar) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg (H.clock_pos n).le _
  have hle : H.clock (n + 1) ^ (3 * Freedman.uPar) ≤ x :=
    Real.rpow_le_rpow (H.clock_pos _).le (clock_antitone H (Nat.le_succ n)) (by unfold Freedman.uPar; positivity)
  have hsw : ((st.activeSet \ se.activeSet).card : ℝ) ≤ (2 * C / c * x) * (H.L : ℝ) ^ 3 := by
    obtain ⟨G, hG, hcov⟩ := hord
    have hmem : (false, n + 1) ∈ outIndex H (n + 1) := by
      rw [outIndex, mem_famIndex]; exact Or.inl ⟨rfl, by simp, by simp, hn⟩
    refine card_of_cover hG (fun v hv => ?_) (hNum.sep_ge (n + 1) hn _ hmem)
      (hNum.sep_le (n + 1) hn _ hmem) ((ord_density hC hc (n + 1)).trans
        (mul_le_mul_of_nonneg_left hle (by positivity)))
    simp only [Finset.mem_sdiff, GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not] at hv
    exact hcov v (by simpa [GlobalStageState.terminalSet] using hv.2)
      (by simpa [GlobalStageState.terminalSet] using hv.1)
  have hWS : (W.card : ℝ) ≤ (8 * x) * (H.L : ℝ) ^ 3 := by
    rcases hW with rfl | ⟨hcl, G, hG, hcov⟩
    · rw [Finset.card_empty, Nat.cast_zero]; positivity
    · have hmem : (true, n + 1) ∈ outIndex H (n + 1) := by
        rw [outIndex, mem_famIndex]; exact Or.inr ⟨rfl, by simp, by simp, hcl⟩
      exact card_of_cover hG hcov (hNum.sep_ge (n + 1) hn _ hmem) (hNum.sep_le (n + 1) hn _ hmem)
        ((clr_density (n + 1)).trans (mul_le_mul_of_nonneg_left hle (by norm_num)))
  refine ⟨by rw [hN]; exact Finset.sdiff_subset.trans hsub, ?_⟩
  have h0 : st.activeSet \ N.activeSet ⊆ (st.activeSet \ se.activeSet) ∪ W := by
    rw [hN]
    intro v hv
    simp only [Finset.mem_sdiff, Finset.mem_union, not_and, not_not] at hv ⊢
    by_cases h : v ∈ se.activeSet
    · exact Or.inr (hv.2 h)
    · exact Or.inl ⟨hv.1, h⟩
  have h1 : ((st.activeSet \ N.activeSet).card : ℝ) ≤ ((st.activeSet \ se.activeSet).card : ℝ) + W.card := by
    exact_mod_cast (Finset.card_le_card h0).trans (Finset.card_union_le _ _)
  rw [ht, ← hx]
  refine h1.trans ((add_le_add hsw hWS).trans (le_of_eq ?_))
  ring

/-- The first reset does not change the terminals. -/
lemma execNextM_terminalSet {X : Type} {V : X → Type} (D : ExecDataM P H X V) (ω : FullOmega H.L H.m X V)
    (s : Fin H.m) (st : ℝ → GlobalStageState H.L) (E : ℝ) :
    (execNextM D ω s st E).terminalSet = (sweepEndM (D.sched s) ω (D.dec ω s st E) (st E)).terminalSet := rfl

lemma execNextM_stage {X : Type} {V : X → Type} (D : ExecDataM P H X V) (ω : FullOmega H.L H.m X V)
    (s : Fin H.m) (st : ℝ → GlobalStageState H.L) (E : ℝ) : (execNextM D ω s st E).stage = s.val + 1 := rfl

lemma updateActiveR_active {L : ℕ} [NeZero L] (st : GlobalStageState L) (r rs : {i // i ∈ st.activeSet} → ℂ) :
    (updateActiveR st r rs).activeSet = st.activeSet := rfl

end Dens

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}
  {z : Hz k} {T : StoredData z.I}

/-- (R8) at one stage and one energy. -/
theorem StageView.removedLe {ω : z.Om} {n : ℕ} {hn : n + 1 ≤ z.H.m} {st : ℝ → GlobalStageState z.H.L}
    {cuts : Finset ℝ} {E : ℝ} {N : GlobalStageState z.H.L} (V : StageView z T ω n hn st cuts E N)
    (h4 : JoinRow z T) (hE : E ∈ Ioo z.P.u z.P.v) : RemovedLe (remC k.q) (st E) N := by
  have ht := (V.in_legal hE).2
  have hq0 : 0 < k.q := by linarith [k.hq_lo]
  have hswC : 1 ≤ GapC.Geo.swCord Freedman.BPar 4096 :=
    GapC.Geo.one_le_swCord (by unfold Freedman.BPar; exact Nat.one_le_pow _ _ (by norm_num)) (by norm_num)
  have hord := (h4 ω ⟨n, hn⟩ st cuts V.buf E hE V.off).ord
  have hsub0 : (execNextM (Ex3 z T) ω ⟨n, hn⟩ st E).activeSet ⊆ (st E).activeSet := by
    intro i hi
    have hi' := Bdry.mem_next_iff.1 hi
    exact activeSet_sweepEndM_subset _ _ _ _ hi'
  have hord' : OrdInstall z.H.L (stdScales z.H (GapC.Geo.swCord Freedman.BPar 4096) (GapC.Geo.swSep k.q))
      (n + 1) (st E).terminalSet (execNextM (Ex3 z T) ω ⟨n, hn⟩ st E).terminalSet := by
    rw [execNextM_terminalSet]
    with_reducible exact hord
  have hgen := fun W hW N hN => removedLe_of_groups (N := N) (W := W) hswC (GapC.Geo.swSep_pos hq0)
    z.facts.install hn ht hsub0 hord' hW hN
  have hhalf := V.half
  cases hhalf with
  | noclear => exact hgen ∅ (Or.inl rfl) _ (Finset.sdiff_empty).symm
  | clear W F hcl R hTT zz rs hz =>
    have hmt := R.leg.t_eq
    rw [execNextM_stage] at hmt
    have hins := clrInstall_std (C_ord := GapC.Geo.swCord Freedman.BPar 4096) (c_o := GapC.Geo.swSep k.q)
      (k := n + 1) R.rule hmt z.facts.quarter
    refine hgen W (Or.inr ⟨hcl, hins⟩) _ ?_
    rw [updateActiveR_active, applySimultaneousCommit_activeSet]

/-- **(R8) for the finished run**, for every choice of the constants; the constant is `remC k.q`. -/
theorem finR8 (k : Consts3 ha hab hb) : FinR8 k := by
  refine ⟨remC k.q, one_le_remC (by linarith [k.hq_lo]), ?_⟩
  intro z T L h1 h2 h3 h4 h5 G ω n hn E hE hc
  have V := run_stageView L h1 h2 h3 h4 h5 G ω n hn hE hc
  have h := V.removedLe h4 hE
  with_reducible exact h

end

end Anderson3D.AugSweep
