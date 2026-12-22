import Anderson3D.GapCRowSums

/-!
# Part C, rows after a commit, part 5: the hypotheses, and the exported transfer statements

* `CommitRows` : the standing data at one energy: a legal state `st`, the clearing rule, the collapsed
  metric after the commit, smallness of the clock, and the local heat facts of every successful core.
* `CommitRows.h1_row_sq` (H1), `CommitRows.h2_cube_sq` (H2) : for the comparison of the forms.

* `CommitRows.decay_post` , `pre_diag_le`, `pre_ward` : decay, diagonal and row bounds of the inverses.
-/

namespace Anderson3D.GapCRow

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.ResetGeom Anderson3D.StageTrans Anderson3D.HeatExec
open AndersonTools

noncomputable section

/-- Smallness of the clock used beyond distance `t^-3`. -/
def RowTail (P : ScaleParams) (t : ℝ) : Prop :=
  (6 / cDamp P t) ^ 2 * (1 + Zsum (t ^ 2)) * (1 + 2 / t ^ 2) * Real.exp (-(1 / (2 * t))) ≤ t ^ (10 : ℕ)

/-- **Standing hypotheses at one energy.** `heat` is the local input of Part B. -/
structure CommitRows (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool)
    (st : GlobalStageState H.L) (V F : Finset (Torus3D H.L)) (leaf : Torus3D H.L → Prop)
    (C_out : ℝ) where
  leg : LegalStageBoundary P H η st
  small : RowSmall P st.t
  tail : RowTail P st.t
  size : 4 * (Nat.ceil (2 * (P.C_met * st.t ^ (-(103 / 100 : ℝ)))) + 2) + 2 < H.L
  rule : GapC.ClearingRule st V F leaf
  met : ∀ x y : Torus3D H.L,
    (torusL1Dist H.L x y : ℝ) / 2 - P.C_met * st.t ^ (-(103 / 100 : ℝ)) ≤
      collapsedDist H.L (applySimultaneousCommit st P.σ η V F).terminalSet x y
  C_out_nn : 0 ≤ C_out
  inp : Finset (Torus3D H.L) → HeatBoxInput H.L
  ΔG : Finset (Torus3D H.L) → Matrix (Torus3D H.L) (Torus3D H.L) ℂ
  DG : Finset (Torus3D H.L) → Matrix (Torus3D H.L) (Torus3D H.L) ℂ
  heat : ∀ B ∈ rule.Succ, GroupHeat st (applySimultaneousCommit st P.σ η V F) B (rule.T_ext B) C_out
    (inp B) (ΔG B) (DG B)

namespace CommitRows

variable {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool}
  {st : GlobalStageState H.L} {V F : Finset (Torus3D H.L)} {leaf : Torus3D H.L → Prop} {C_out : ℝ}

section

variable (R : CommitRows P H η st V F leaf C_out)

include R

lemma t_pos : 0 < st.t := R.leg.t_eq ▸ H.clock_pos st.stage
lemma t_le4 : st.t ≤ 1 / 4 := R.small.entry.1
lemma t_le1 : st.t ≤ 1 := by have := R.t_le4; linarith
lemma c_pos : 0 < cDamp P st.t := by
  have := R.t_pos; have := P.hcr_pos; unfold cDamp; positivity
lemma tau_nonneg : 0 ≤ tauErr P st.t := by
  unfold tauErr
  have := cutErr_nonneg (g := 6 / cDamp P st.t) (ν := st.t ^ 2) (ε := st.t ^ (5001 : ℕ))
    (R := 1 / 2 * st.t ^ (-4 : ℝ)) (pow_pos R.t_pos 2) (pow_nonneg R.t_pos.le _)
  linarith

omit R in
lemma surv_sub : (applySimultaneousCommit st P.σ η V F).activeSet ⊆ st.activeSet := by
  rw [applySimultaneousCommit_activeSet]; exact Finset.sdiff_subset

/-- The rows of the change are local changes. -/
theorem localRows : LocalRows (applySimultaneousCommit st P.σ η V F).activeSet
    ((applySimultaneousCommit st P.σ η V F).fullRes - st.fullRes) R.rule.Succ (NearCore st)
    (fun B => (R.inp B).A0 \ ((R.inp B).B ∪ R.rule.T_ext B)) (fun B => R.ΔG B + R.DG B)
    (tauErr P st.t) (st.t ^ 2 / 4) := fun _ hi =>
  row_change_local R.leg R.small R.size R.rule R.met R.inp R.ΔG R.DG R.heat hi

theorem localBounds : ∀ B ∈ R.rule.Succ,
    LocalBounds ((R.inp B).A0 \ ((R.inp B).B ∪ R.rule.T_ext B)) (R.ΔG B + R.DG B) (locC C_out) st.t :=
  fun B hB => by
    have h := localBounds_of_success (R.inp B) (R.rule.T_ext B) (R.ΔG B) (R.DG B)
      (by rw [(R.heat B hB).t_eq]; exact R.t_le1) R.C_out_nn (R.heat B hB).success
    rwa [(R.heat B hB).t_eq] at h

/-- Two cores near a set of diameter `t^-5` coincide. -/
theorem uniq : ∀ B ∈ R.rule.Succ, ∀ B' ∈ R.rule.Succ, ∀ i i', NearCore st B i → NearCore st B' i' →
    dR i i' ≤ st.t ^ (-5 : ℝ) → B = B' := by
  rintro B hB B' hB' i i' ⟨b, hb, hd⟩ ⟨b', hb', hd'⟩ hii
  have ht := R.t_pos
  have ht4 := R.t_le4
  by_contra hne
  have h1 := R.rule.group_sep ht ht4 hB hB' hne (Finset.mem_union_left _ hb)
    (Finset.mem_union_left _ hb')
  obtain ⟨h2, h3⟩ := rpow_four_facts ht ht4
  have h4 : dR b b' ≤ 6 * st.t ^ (-4 : ℝ) + st.t ^ (-5 : ℝ) := by
    have h5 := dR_triangle b i b'
    have h6 := dR_triangle i i' b'
    rw [dR_comm b i] at h5; linarith
  have h5 : st.t ^ (-5 : ℝ) ≤ 1 / 64 * st.t ^ (-(8 : ℝ)) := by
    have h6 : st.t ^ (-5 : ℝ) = st.t ^ (3 : ℕ) * st.t ^ (-(8 : ℝ)) := by
      rw [← Real.rpow_natCast st.t 3, ← Real.rpow_add ht]; norm_num
    have h7 : st.t ^ 3 ≤ 1 / 64 := by
      calc st.t ^ 3 ≤ (1 / 4) ^ 3 := pow_le_pow_left₀ ht.le ht4 3
        _ = _ := by norm_num
    rw [h6]; exact mul_le_mul_of_nonneg_right h7 (Real.rpow_nonneg ht.le _)
  unfold dR at h4
  rw [h3] at h1 h5
  nlinarith

lemma nu_pos : 0 < st.t ^ 2 / 4 := by have := R.t_pos; positivity

/-- **H1**: row square mass of the change, `(2 C + 2) t^s`. -/
theorem h1_row_sq {i : Torus3D H.L} (hi : i ∈ (applySimultaneousCommit st P.σ η V F).activeSet) :
    st.t * ∑ j ∈ (applySimultaneousCommit st P.σ η V F).activeSet,
      ‖(applySimultaneousCommit st P.σ η V F).fullRes i j - st.fullRes i j‖ ^ 2 ≤
      (2 * locC C_out + 2) * st.t ^ Freedman.sPar :=
  R.localRows.row_sq R.localBounds (locC_nonneg R.C_out_nn) R.t_pos R.t_le1 R.nu_pos R.tau_nonneg
    R.small.err hi

/-- **H2**: square mass of the change in a set of diameter `≤ t^-5`. -/
theorem h2_cube_sq (Qc : Finset (Torus3D H.L))
    (hQ : ∀ x ∈ Qc, ∀ y ∈ Qc, (torusL1Dist H.L x y : ℝ) ≤ st.t ^ (-5 : ℝ)) :
    st.t * ∑ i ∈ (applySimultaneousCommit st P.σ η V F).activeSet ∩ Qc,
      ∑ j ∈ (applySimultaneousCommit st P.σ η V F).activeSet ∩ Qc,
        ‖(applySimultaneousCommit st P.σ η V F).fullRes i j - st.fullRes i j‖ ^ 2 ≤
      (2 * locC C_out + 54) * st.t ^ (-(1 + (1 / 2 : ℝ) * Freedman.deltaPar)) :=
  R.localRows.cube_sq R.uniq R.localBounds (locC_nonneg R.C_out_nn) R.t_pos R.t_le1 R.nu_pos
    R.tau_nonneg R.small.err Qc hQ

/-- Row fourth sum of the change. -/
theorem row_four {i : Torus3D H.L} (hi : i ∈ (applySimultaneousCommit st P.σ η V F).activeSet) :
    st.t ^ 2 * ∑ j ∈ (applySimultaneousCommit st P.σ η V F).activeSet,
      ‖(applySimultaneousCommit st P.σ η V F).fullRes i j - st.fullRes i j‖ ^ 4 ≤
      (8 * locC C_out + 8) *
        (st.t ^ (Freedman.sPar / 2) * st.t ^ ((1 + Freedman.deltaPar) / 4)) ^ 4 :=
  R.localRows.row_four R.localBounds (locC_nonneg R.C_out_nn) R.t_pos R.t_le1 R.nu_pos R.tau_nonneg
    R.small.err hi

/-- Diagonal change. -/
theorem diag_change {i : Torus3D H.L} (hi : i ∈ (applySimultaneousCommit st P.σ η V F).activeSet) :
    ‖(applySimultaneousCommit st P.σ η V F).fullRes i i - st.fullRes i i‖ ≤
      (locC C_out + 2) * st.t ^ (Freedman.sPar / 2) :=
  R.localRows.diag R.localBounds (locC_nonneg R.C_out_nn) R.t_pos R.t_le1 R.nu_pos R.tau_nonneg
    R.small.err hi

/-- Weighted change at distance `≤ t^-3`. -/
theorem near_change {i j : Torus3D H.L} (hi : i ∈ (applySimultaneousCommit st P.σ η V F).activeSet)
    (hj : j ∈ (applySimultaneousCommit st P.σ η V F).activeSet) (hd : dR i j ≤ st.t ^ (-3 : ℝ)) :
    (1 + dR i j) ^ Freedman.betaPar *
      ‖(applySimultaneousCommit st P.σ η V F).fullRes i j - st.fullRes i j‖ ≤
      (locC C_out + 2) * st.t ^ (Freedman.sPar / 2) :=
  R.localRows.spatial R.localBounds (locC_nonneg R.C_out_nn) R.t_pos R.t_le1 R.nu_pos R.tau_nonneg
    R.small.err hi hj hd

/-- Splitting of the diagonal change. -/
theorem diag_split (i : Torus3D H.L) :
    ∃ a b : Torus3D H.L → ℂ,
      (∀ j, (applySimultaneousCommit st P.σ η V F).fullRes j j - st.fullRes j j = a j + b j) ∧
      (∀ j, ‖a j‖ ≤ 2 * locC C_out) ∧
      (∑ j ∈ (applySimultaneousCommit st P.σ η V F).activeSet.filter
          (fun j => dR i j ≤ st.t ^ (-3 : ℝ)), ‖a j‖ ^ 2 ≤
        locC C_out * st.t ^ (-(1 : ℝ) + Freedman.ePar - Freedman.nuPar)) ∧
      (∀ j ∈ (applySimultaneousCommit st P.σ η V F).activeSet, dR i j ≤ st.t ^ (-3 : ℝ) →
        ‖b j‖ ≤ (locC C_out + 1) * st.t ^ ((31 / 100 : ℝ) * Freedman.deltaPar)) :=
  R.localRows.diag_split R.uniq R.localBounds (locC_nonneg R.C_out_nn) R.t_pos
    (by have := R.t_le4; linarith) R.nu_pos R.tau_nonneg R.small.err i

/-- **Invertibility and decay after the commit.** -/
theorem decay_post :
    (applySimultaneousCommit st P.σ η V F).fullOp * (applySimultaneousCommit st P.σ η V F).fullRes = 1 ∧
    (applySimultaneousCommit st P.σ η V F).fullRes * (applySimultaneousCommit st P.σ η V F).fullOp = 1 ∧
    ∀ i ∈ (applySimultaneousCommit st P.σ η V F).activeSet,
      ∀ j ∈ (applySimultaneousCommit st P.σ η V F).activeSet,
      ‖(applySimultaneousCommit st P.σ η V F).fullRes i j‖ ≤
        6 / cDamp P st.t * Real.exp (-(st.t ^ 2 * dR i j)) := by
  have ht := R.t_pos
  have hcr := P.hcr_pos
  refine stage_decay (applySimultaneousCommit st P.σ η V F) R.size R.c_pos R.small.entry.2.2.1
    (by positivity) R.small.rate R.small.met (fun x hx => ?_) subset_rfl R.met
  have hs := applySimultaneousCommit_site_surv st P.σ η V F hx
  rw [hs.2.2.2.2.2.1]
  exact mul_le_mul_of_nonneg_left (by linarith [(R.leg.r_bounds x hs.1).1]) ht.le

end

end CommitRows

/-- Bound of the diagonal of the inverse at a state with zero lag. -/
def diagC (P : ScaleParams) : ℝ := P.C_r / P.c_A + P.C_r / P.c_A ^ 2

section Pre

variable {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}

lemma diagC_pos (P : ScaleParams) : 0 < diagC P := by
  have h1 := P.hcA_pos; have h2 : 0 < P.C_r := P.hcr_pos.trans_le P.hcr_le
  unfold diagC; positivity

/-- At exact reset the diagonal of the inverse is `r/A` (coupled) or `r/ℓ²` (auxiliary). -/
theorem pre_diag_le (hleg : LegalStageBoundary P H η st) {i : Torus3D H.L} (hi : i ∈ st.activeSet) :
    ‖st.fullRes i i‖ ≤ diagC P := by
  have hcA := P.hcA_pos
  have hCr : 0 < P.C_r := P.hcr_pos.trans_le P.hcr_le
  have hU := hleg.exact_reset i hi
  have hA := (hleg.A_bounds i hi).1
  have hr := (hleg.r_bounds i hi).2.2
  have hA0 : 0 < ‖st.siteA i‖ := hcA.trans_le hA
  unfold diagC
  by_cases hk : (st.site i).kind = .coupled
  · have h1 : st.siteA i * st.fullRes i i = (st.site i).rExact := by
      unfold GlobalStageState.siteU at hU; unfold GlobalStageState.siteA
      rw [ite_eq_left hk] at hU ⊢
      unfold Replay.U_coupled at hU; exact sub_eq_zero.1 hU
    have h2 : ‖st.siteA i‖ * ‖st.fullRes i i‖ ≤ P.C_r := by rw [← norm_mul, h1]; exact hr
    have h3 : ‖st.fullRes i i‖ ≤ P.C_r / P.c_A := by
      rw [le_div_iff₀ hcA, mul_comm]
      exact (mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans h2
    have h4 : 0 ≤ P.C_r / P.c_A ^ 2 := by positivity
    linarith
  · have hAe : st.siteA i = ((st.site i).ℓ : ℂ) := by
      unfold GlobalStageState.siteA; rw [ite_eq_right hk]
    have hℓ0 : ((st.site i).ℓ : ℂ) ≠ 0 := by rw [← hAe]; exact norm_pos_iff.1 hA0
    have h1 : st.siteA i ^ 2 * st.fullRes i i = (st.site i).rExact := by
      unfold GlobalStageState.siteU at hU
      rw [ite_eq_right hk] at hU
      unfold Replay.U_aux at hU
      rw [hAe]
      have h2 := sub_eq_zero.1 hU
      rw [eq_div_iff hℓ0] at h2
      rw [← h2]; ring
    have h2 : ‖st.siteA i‖ ^ 2 * ‖st.fullRes i i‖ ≤ P.C_r := by
      rw [← norm_pow, ← norm_mul, h1]; exact hr
    have h3 : ‖st.fullRes i i‖ ≤ P.C_r / P.c_A ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcA.le hA 2) (norm_nonneg _)).trans h2
    have h4 : 0 ≤ P.C_r / P.c_A := by positivity
    linarith

/-- **Ward bound of a row** at a state with zero lag. -/
theorem pre_ward (hleg : LegalStageBoundary P H η st) {i : Torus3D H.L} (hi : i ∈ st.activeSet) :
    st.t * ∑ j ∈ st.activeSet, ‖st.fullRes i j‖ ^ 2 ≤ diagC P / P.c_r := by
  classical
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  have ht : 0 < st.t := hleg.t_eq ▸ H.clock_pos st.stage
  have hcr := P.hcr_pos
  let r : Torus3D H.L → ℂ := fun x => if x ∈ st.activeSet then (st.site x).rExact else 0
  let M : Matrix (Torus3D H.L) (Torus3D H.L) ℂ := -Operator.torusAdj3D H.L - (st.E : ℂ) • 1
  have hMh : Mᴴ = M := by
    have h1 := (negTorusAdj3D_props H.L hL3).1.eq
    dsimp only [M]
    rw [Matrix.conjTranspose_sub, h1, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  have hdiag : (fun x => ((st.site x).a : ℂ) - (st.t : ℂ) * r x) = st.physDiag := by
    funext x
    by_cases hx : x ∈ st.activeSet
    · have hk : (st.site x).kind ≠ .terminal := (Finset.mem_filter.1 hx).2
      dsimp only [r]; rw [ite_eq_left hx]
      unfold GlobalStageState.physDiag
      cases h : (st.site x).kind
      · rfl
      · rfl
      · exact absurd h hk
    · have hk : (st.site x).kind = .terminal := by
        by_contra h; exact hx (by simp [GlobalStageState.activeSet, h])
      dsimp only [r]; rw [ite_eq_right hx]
      simp [GlobalStageState.physDiag, hk]
  have hinv : (M + Matrix.diagonal fun x => ((st.site x).a : ℂ) - (st.t : ℂ) * r x) * st.fullRes = 1 := by
    have h1 : M + Matrix.diagonal (fun x => ((st.site x).a : ℂ) - (st.t : ℂ) * r x) = st.fullOp := by
      rw [hdiag]; dsimp only [M]; unfold GlobalStageState.fullOp; abel
    rw [h1]; exact hleg.inv_right
  have hward := Replay.ward_diag_imag_eq M st.fullRes (fun x => (st.site x).a) st.t r hMh hinv i
  have hsym : ∀ x y, st.fullRes x y = st.fullRes y x := fun x y =>
    congrFun (congrFun (fullRes_transpose hL3 st hleg.inv_left) y) x
  have h1 : P.c_r * (st.t * ∑ j ∈ st.activeSet, ‖st.fullRes i j‖ ^ 2) ≤ (st.fullRes i i).im := by
    rw [hward, Finset.mul_sum, Finset.mul_sum]
    calc ∑ j ∈ st.activeSet, P.c_r * (st.t * ‖st.fullRes i j‖ ^ 2)
        ≤ ∑ j ∈ st.activeSet, st.t * (r j).im * ‖st.fullRes j i‖ ^ 2 :=
          Finset.sum_le_sum fun j hj => by
            dsimp only [r]; rw [ite_eq_left hj, hsym i j]
            have h2 := (hleg.r_bounds j hj).1
            have h3 : 0 ≤ st.t * ‖st.fullRes j i‖ ^ 2 := by positivity
            nlinarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ hj => by
          dsimp only [r]; rw [ite_eq_right hj]; simp
  have h2 := (h1.trans (Complex.im_le_norm _)).trans (pre_diag_le hleg hi)
  rw [le_div_iff₀ hcr]; linarith

end Pre

end

end Anderson3D.GapCRow
