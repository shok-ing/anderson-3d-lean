import Anderson3D.BdryResetSup
import Anderson3D.GapCRowCommit

/-!
# Boundary values, step (11), part 7: reset and commit, for all survivors, with the constants of the band

* `legal_row_sum` : at a legal state the rows of `F` have sums at most `C_A² diagC / c_r` (Ward).
* `reset_green_legal` : an exact reset which ENDS at a legal state moves every active entry of the full
  inverse by at most `resetC P` times the maximum norm of the correction. Only the state after the reset
  is used: the reset is read backwards.
* `commit_green_change` : a commit moves every entry of the full inverse at two survivors, near or far,
  by at most `commitC P C_out · t^(s/2)`.
-/

namespace Anderson3D.Bdry

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.StageTrans
open Anderson3D.GapCRow Anderson3D.GapALegal Anderson3D.ResetGeom
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool}

/-- Bound of the row sums of `F` at a legal state. -/
def rowF (P : ScaleParams) : ℝ := P.C_A ^ 2 * (diagC P / P.c_r)

theorem legal_row_sum {st : GlobalStageState H.L} (hleg : LegalStageBoundary P H η st)
    (i : {x // x ∈ st.activeSet}) : ∑ j, st.activeF i j ≤ rowF P := by
  have ht : 0 < st.t := hleg.t_eq ▸ H.clock_pos st.stage
  have hCA : 0 ≤ P.C_A := P.hcA_pos.le.trans P.hcA_le
  have hA := fun j (hj : j ∈ st.activeSet) => (hleg.A_bounds j hj).2.1
  have key : ∀ j : {x // x ∈ st.activeSet},
      st.activeF i j ≤ P.C_A ^ 2 * (st.t * ‖st.fullRes i.1 j.1‖ ^ 2) := by
    intro j
    have h2 : 0 ≤ st.t * ‖st.fullRes i.1 j.1‖ ^ 2 := by positivity
    unfold GlobalStageState.activeF GlobalStageState.activeK
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      by_cases hk : (st.site i.1).kind = .coupled
      · unfold GlobalStageState.siteWdiag
        rw [ite_eq_left hk, hleg.exact_reset i.1 i.2, norm_zero]
        have : 0 ≤ P.C_A ^ 2 * (st.t * ‖st.fullRes i.1 i.1‖ ^ 2) := by positivity
        simpa using this
      · have hAe : st.siteA i.1 = ((st.site i.1).ℓ : ℂ) := by
          unfold GlobalStageState.siteA; rw [ite_eq_right hk]
        have h1 := hA i.1 i.2
        rw [hAe] at h1
        unfold GlobalStageState.siteWdiag
        rw [ite_eq_right hk, norm_mul, mul_pow]
        have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        calc st.t * (‖((st.site i.1).ℓ : ℂ)‖ ^ 2 * ‖st.fullRes i.1 i.1‖ ^ 2) =
            ‖((st.site i.1).ℓ : ℂ)‖ ^ 2 * (st.t * ‖st.fullRes i.1 i.1‖ ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h3 h2
    · rw [ite_eq_right hij, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht]
      calc st.t * ‖st.siteA i.1‖ * ‖st.fullRes i.1 j.1‖ ^ 2 * ‖st.siteA j.1‖ =
          (‖st.siteA i.1‖ * ‖st.siteA j.1‖) * (st.t * ‖st.fullRes i.1 j.1‖ ^ 2) := by ring
        _ ≤ (P.C_A * P.C_A) * (st.t * ‖st.fullRes i.1 j.1‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hA _ i.2) (hA _ j.2) (norm_nonneg _) hCA) h2
        _ = _ := by ring
  calc ∑ j, st.activeF i j ≤ ∑ j : {x // x ∈ st.activeSet},
        P.C_A ^ 2 * (st.t * ‖st.fullRes i.1 j.1‖ ^ 2) := Finset.sum_le_sum fun j _ => key j
    _ = P.C_A ^ 2 * (st.t * ∑ j ∈ st.activeSet, ‖st.fullRes i.1 j‖ ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_coe_sort st.activeSet fun j => ‖st.fullRes i.1 j‖ ^ 2]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pre_ward hleg i.2) (sq_nonneg _)

/-- Constant of an exact reset; it depends on the band constants only. -/
def resetC (P : ScaleParams) : ℝ :=
  2 * Real.sqrt (diagC P / P.c_r) * max (1 / P.c_A) (diagC P) * (Real.sqrt (rowF P) + 1)

lemma resetC_nonneg (P : ScaleParams) : 0 ≤ resetC P := by
  have h := (diagC_pos P).le
  have : 0 ≤ max (1 / P.c_A) (diagC P) := le_max_of_le_right h
  unfold resetC; positivity

/-- **Green increments, exact reset ending at a legal state.** -/
theorem reset_green_legal (st : GlobalStageState H.L) (hTT : IsUnit (termBlockReal st).det)
    (z rS : {i // i ∈ st.activeSet} → ℂ)
    (hleg : LegalStageBoundary P H η (updateActiveR st (fun k => (st.site k.1).rExact + z k) rS))
    {ε : ℝ} (hz : ‖z‖ ≤ P.c_r / 2) (hzε : ‖z‖ ≤ ε) {i j : Torus3D H.L} (hi : i ∈ st.activeSet)
    (hj : j ∈ st.activeSet) :
    ‖(updateActiveR st (fun k => (st.site k.1).rExact + z k) rS).fullRes i j - st.fullRes i j‖ ≤
      resetC P * ε := by
  set st' := updateActiveR st (fun k => (st.site k.1).rExact + z k) rS with hst
  have ht' : st'.t = st.t := rfl
  have ht : 0 < st'.t := hleg.t_eq ▸ H.clock_pos st'.stage
  have ht1 : st'.t ≤ 1 := by rw [hleg.t_eq]; exact H.clock_le_one _
  have hTT' : IsUnit (termBlockReal st').det := hTT
  let w : {k // k ∈ st'.activeSet} → ℂ := fun k => -z k
  have hw : ‖w‖ = ‖z‖ := norm_neg z
  have h := reset_green_change_sup (by have := H.hL_ge8; omega) st' ht
    (fun k hk => P.hcell_pos.trans_le (hleg.ell_bounds k hk).1) hTT' w
    (fun k => (st.site k.1).rStored) P.hcr_pos P.hcA_pos (diagC_pos P).le (hw.le.trans hz)
    (hw.le.trans hzε) (legal_row_sum hleg) (fun k hk => (hleg.r_bounds k hk).1)
    (fun k hk => (hleg.A_bounds k hk).1) (fun k hk => pre_diag_le hleg hk) (i := i) (j := j) hi hj
  have hback : (updateActiveR st' ((fun k => (st'.site k.1).rExact) + w)
      fun k => (st.site k.1).rStored).fullRes = st.fullRes := by
    have hd : (updateActiveR st' ((fun k => (st'.site k.1).rExact) + w)
        fun k => (st.site k.1).rStored).physDiag = st.physDiag := by
      funext x
      by_cases hx : x ∈ st.activeSet
      · have h1 := updateActiveR_rExact st' ((fun k => (st'.site k.1).rExact) + w)
          (fun k => (st.site k.1).rStored) x hx
        have h2 : (st'.site x).rExact = (st.site x).rExact + z ⟨x, hx⟩ :=
          updateActiveR_rExact st _ rS x hx
        have h3 : ((updateActiveR st' ((fun k => (st'.site k.1).rExact) + w)
            fun k => (st.site k.1).rStored).site x).rExact = (st.site x).rExact := by
          rw [h1]
          change (st'.site x).rExact + -z ⟨x, hx⟩ = _
          rw [h2]; ring
        have hk : (st.site x).kind ≠ .terminal := (Finset.mem_filter.1 hx).2
        unfold GlobalStageState.physDiag
        rw [h3]
        change (match (st.site x).kind with
          | .terminal => ((st.site x).a : ℂ)
          | _ => ((st.site x).a : ℂ) - (st.t : ℂ) * (st.site x).rExact) = _
        rfl
      · have hk : (st.site x).kind = .terminal := by
          by_contra h; exact hx (by simp [GlobalStageState.activeSet, h])
        unfold GlobalStageState.physDiag
        change (match (st.site x).kind with
          | .terminal => ((st.site x).a : ℂ)
          | _ => _) = _
        rw [hk]
    unfold GlobalStageState.fullRes GlobalStageState.fullOp
    rw [hd]
    rfl
  rw [hback, norm_sub_rev] at h
  refine h.trans ?_
  have hε : 0 ≤ ε := (norm_nonneg z).trans hzε
  have hC : 0 ≤ 2 * Real.sqrt (diagC P / P.c_r) * max (1 / P.c_A) (diagC P) :=
    mul_nonneg (by positivity) (le_max_of_le_right (diagC_pos P).le)
  have h4 : Real.sqrt st'.t ≤ 1 := Real.sqrt_le_one.2 ht1
  have h5 : (Real.sqrt (rowF P) + Real.sqrt st'.t) * ε ≤ (Real.sqrt (rowF P) + 1) * ε :=
    mul_le_mul_of_nonneg_right (by linarith) hε
  refine (mul_le_mul_of_nonneg_left h5 hC).trans (le_of_eq ?_)
  unfold resetC; ring

/-- Constant of a commit. -/
def commitC (P : ScaleParams) (C_out : ℝ) : ℝ := locC C_out + 2 + 48 / P.c_r

lemma commitC_nonneg {C_out : ℝ} (h : 0 ≤ C_out) : 0 ≤ commitC P C_out := by
  have h1 := locC_nonneg h
  have h2 := P.hcr_pos
  unfold commitC; positivity

/-- **Green increments, commit, for every pair of survivors.** -/
theorem commit_green_change {st : GlobalStageState H.L} {V F : Finset (Torus3D H.L)}
    {leaf : Torus3D H.L → Prop} {C_out : ℝ} (R : CommitRows P H η st V F leaf C_out)
    {i j : Torus3D H.L} (hi : i ∈ (applySimultaneousCommit st P.σ η V F).activeSet)
    (hj : j ∈ (applySimultaneousCommit st P.σ η V F).activeSet) :
    ‖(applySimultaneousCommit st P.σ η V F).fullRes i j - st.fullRes i j‖ ≤
      commitC P C_out * st.t ^ (Freedman.sPar / 2) := by
  have ht := R.t_pos
  have ht1 := R.t_le1
  have hcr := P.hcr_pos
  have hloc := locC_nonneg R.C_out_nn
  have hp : 0 < st.t ^ (Freedman.sPar / 2) := Real.rpow_pos_of_pos ht _
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  by_cases hd : dR i j ≤ st.t ^ (-3 : ℝ)
  · have h := R.near_change hi hj hd
    have h1 : 1 ≤ (1 + dR i j) ^ Freedman.betaPar :=
      Real.one_le_rpow (by linarith [dR_nonneg i j]) (by unfold Freedman.betaPar; norm_num)
    refine (le_mul_of_one_le_left (norm_nonneg _) h1).trans (h.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ hp.le
    unfold commitC
    have : 0 ≤ 48 / P.c_r := by positivity
    linarith
  · rw [not_le] at hd
    have hsub := CommitRows.surv_sub (P := P) (H := H) (η := η) (st := st) (V := V) (F := F)
    have hdec := R.decay_post.2.2 i hi j hj
    have hpre := (stage_decay st (T := (applySimultaneousCommit st P.σ η V F).terminalSet)
      (b := P.C_met * st.t ^ (-(103 / 100 : ℝ))) (c := cDamp P st.t) (ν := st.t ^ 2) R.size R.c_pos
      R.small.entry.2.2.1 (by positivity) R.small.rate R.small.met (fun x hx => by
        unfold cDamp
        exact mul_le_mul_of_nonneg_left (by linarith [(R.leg.r_bounds x hx).1]) ht.le)
      (by rw [applySimultaneousCommit_terminalSet]; exact Finset.subset_union_left) R.met).2.2 i
        (hsub hi) j (hsub hj)
    have hx : 1 / st.t ≤ st.t ^ 2 * dR i j := by
      have h1 : st.t ^ 2 * st.t ^ (-3 : ℝ) = 1 / st.t := by
        rw [← Real.rpow_natCast, ← Real.rpow_add ht, one_div, ← Real.rpow_neg_one]; norm_num
      rw [← h1]; exact mul_le_mul_of_nonneg_left hd.le (by positivity)
    have hexp : Real.exp (-(st.t ^ 2 * dR i j)) ≤ 2 * st.t ^ 2 := by
      refine (Real.exp_le_exp.2 (neg_le_neg hx)).trans ?_
      have h1 := Real.quadratic_le_exp_of_nonneg (x := 1 / st.t) (by positivity)
      have h2 : 1 / (2 * st.t ^ 2) ≤ Real.exp (1 / st.t) := by
        have h3 : (1 / st.t) ^ 2 / 2 = 1 / (2 * st.t ^ 2) := by field_simp
        have h4 : 0 ≤ 1 / st.t := by positivity
        rw [← h3]; linarith
      rw [Real.exp_neg]
      calc (Real.exp (1 / st.t))⁻¹ ≤ (1 / (2 * st.t ^ 2))⁻¹ := inv_anti₀ (by positivity) h2
        _ = _ := by rw [one_div, inv_inv]
    have hg : 0 ≤ 6 / cDamp P st.t := by have := R.c_pos; positivity
    have h5 : ‖(applySimultaneousCommit st P.σ η V F).fullRes i j - st.fullRes i j‖ ≤
        2 * (6 / cDamp P st.t * (2 * st.t ^ 2)) := by
      have h6 := mul_le_mul_of_nonneg_left hexp hg
      exact (norm_sub_le _ _).trans (by linarith)
    have h7 : 2 * (6 / cDamp P st.t * (2 * st.t ^ 2)) = 48 / P.c_r * st.t := by
      unfold cDamp; field_simp; norm_num
    have h8 : st.t ≤ st.t ^ (Freedman.sPar / 2) := by
      calc st.t = st.t ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by unfold Freedman.sPar; norm_num)
    rw [h7] at h5
    refine h5.trans ((mul_le_mul_of_nonneg_left h8 (by positivity)).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ hp.le
    unfold commitC; linarith

end

end Anderson3D.Bdry
