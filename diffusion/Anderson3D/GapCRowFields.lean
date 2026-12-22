import Anderson3D.GapCRowCommit

/-!
# Part C, rows after a commit, part 6: the row, coordinate and spatial fields

The bounds of the survivors, for the state right after the commit and before the second reset.
All constants are explicit in `P` and `C_out`.

* `fields_basic` : lag, diagonal, shifted cap, fourth sum and weighted lag, from
  `StageTrans.commit_survivor_K_fourth_and_defect`;
* `bPlus_commit` : the lag in the norm `B₊`, of size `t^(3δ/10)`;
* `spatial_commit` : spatial decay with an additive loss `t^(s/2)`.
-/

namespace Anderson3D.GapCRow

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.ResetGeom Anderson3D.StageTrans Anderson3D.HeatExec
open AndersonTools

noncomputable section

/-- Constant of the diagonal change. -/
def dC (C_out : ℝ) : ℝ := locC C_out + 2
/-- Constant of the change of the squared diagonal weights. -/
def wC (P : ScaleParams) (C_out : ℝ) : ℝ :=
  dC C_out * (1 + P.C_A ^ 2 * (2 * diagC P + dC C_out))
/-- Constant of the row square change. -/
def l2C (C_out : ℝ) : ℝ := Real.sqrt (2 * locC C_out + 2)
/-- Constant of the row fourth change. -/
def l4C (C_out : ℝ) : ℝ := (8 * locC C_out + 8) ^ (1 / 4 : ℝ)
/-- Row bound of the inverse before the commit. -/
def rowB (P : ScaleParams) : ℝ := Real.sqrt (diagC P / P.c_r)
/-- Row sum of `F` after the commit. -/
def fC (P : ScaleParams) (C_out : ℝ) : ℝ :=
  P.C_A ^ 2 * (2 * (diagC P / P.c_r) + 2 * (2 * locC C_out + 2))
/-- Constant of the shifted cap loss. -/
def capC (P : ScaleParams) (C_out : ℝ) : ℝ :=
  P.C_A ^ 2 * (l2C C_out * (2 * rowB P + l2C C_out)) + wC P C_out
/-- Constant of the weighted defect. -/
def defC (P : ScaleParams) (C_out : ℝ) : ℝ :=
  2 * fC P C_out * (P.C_A * (locC C_out + 1)) ^ 2 +
    2 * (P.C_A * (2 * locC C_out)) * Real.sqrt 2 * Real.sqrt (P.C_A ^ 2 * locC C_out) +
    P.C_A ^ 4 * dC C_out ^ 2
/-- Constant of the lag. -/
def lagC (P : ScaleParams) (C_out : ℝ) : ℝ := P.C_A * dC C_out
/-- Constant of the lag in the norm `B₊`. -/
def psiC (P : ScaleParams) (C_out : ℝ) : ℝ :=
  Real.sqrt (defC P C_out + (lagC P C_out ^ 2 + (P.C_A * (diagC P + dC C_out)) ^ 2) * lagC P C_out ^ 2) +
    lagC P C_out

section Nonneg

variable (P : ScaleParams) {C_out : ℝ}

lemma CA_nonneg : 0 ≤ P.C_A := P.hcA_pos.le.trans P.hcA_le
lemma dC_pos (h : 0 ≤ C_out) : 0 < dC C_out := by
  have := locC_nonneg h; unfold dC; linarith
lemma wC_nonneg (h : 0 ≤ C_out) : 0 ≤ wC P C_out := by
  have h1 := (dC_pos h).le; have h2 := (diagC_pos P).le; unfold wC; positivity
lemma fC_nonneg (h : 0 ≤ C_out) : 0 ≤ fC P C_out := by
  have h1 := locC_nonneg h; have h2 := (diagC_pos P).le; have h3 := P.hcr_pos.le
  unfold fC; positivity
lemma lagC_nonneg (h : 0 ≤ C_out) : 0 ≤ lagC P C_out := by
  have h1 := (dC_pos h).le; have h2 := CA_nonneg P; unfold lagC; positivity
lemma defC_nonneg (h : 0 ≤ C_out) : 0 ≤ defC P C_out := by
  have h1 := locC_nonneg h; have h2 := CA_nonneg P; have h3 := fC_nonneg P h
  unfold defC; positivity
lemma capC_nonneg (h : 0 ≤ C_out) : 0 ≤ capC P C_out := by
  have h1 := wC_nonneg P h
  have h2 : 0 ≤ l2C C_out := Real.sqrt_nonneg _
  have h3 : 0 ≤ rowB P := Real.sqrt_nonneg _
  unfold capC; positivity
lemma l4C_nonneg (h : 0 ≤ C_out) : 0 ≤ l4C C_out := by
  have h1 := locC_nonneg h; unfold l4C; positivity
lemma psiC_nonneg (h : 0 ≤ C_out) : 0 ≤ psiC P C_out := by
  have := lagC_nonneg P h; unfold psiC; positivity

end Nonneg

namespace CommitRows

variable {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool}
  {st : GlobalStageState H.L} {V F : Finset (Torus3D H.L)} {leaf : Torus3D H.L → Prop} {C_out : ℝ}
  (R : CommitRows P H η st V F leaf C_out)

include R

lemma s_half_le1 : st.t ^ (Freedman.sPar / 2) ≤ 1 :=
  Real.rpow_le_one R.t_pos.le R.t_le1 (by unfold Freedman.sPar; norm_num)

/-- Diagonal of the inverse after the commit. -/
theorem post_diag_le {i : Torus3D H.L} (hi : i ∈ (applySimultaneousCommit st P.σ η V F).activeSet) :
    ‖(applySimultaneousCommit st P.σ η V F).fullRes i i‖ ≤ diagC P + dC C_out := by
  have h1 := R.diag_change hi
  have h2 := pre_diag_le R.leg (surv_sub hi)
  have h3 := mul_le_mul_of_nonneg_left R.s_half_le1 (dC_pos R.C_out_nn).le
  have h4 : ‖(applySimultaneousCommit st P.σ η V F).fullRes i i‖ ≤ ‖st.fullRes i i‖ +
      ‖(applySimultaneousCommit st P.σ η V F).fullRes i i - st.fullRes i i‖ := by
    calc _ = ‖st.fullRes i i +
        ((applySimultaneousCommit st P.σ η V F).fullRes i i - st.fullRes i i)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  unfold dC at *; linarith

/-- Lag after the commit. -/
theorem lag_le {i : Torus3D H.L} (hi : i ∈ (applySimultaneousCommit st P.σ η V F).activeSet) :
    ‖(applySimultaneousCommit st P.σ η V F).siteU i‖ ≤
      lagC P C_out * st.t ^ (Freedman.sPar / 2) := by
  rw [applySimultaneousCommit_siteU_surv st P.σ η V F hi (R.leg.exact_reset i (surv_sub hi)), norm_mul]
  calc _ ≤ P.C_A * (dC C_out * st.t ^ (Freedman.sPar / 2)) :=
        mul_le_mul (R.leg.A_bounds i (surv_sub hi)).2.1 (R.diag_change hi) (norm_nonneg _) (CA_nonneg P)
    _ = _ := by unfold lagC; ring

/-- Change of the squared diagonal weights. -/
theorem wdiag_change :
    ∀ i : {x // x ∈ (applySimultaneousCommit st P.σ η V F).activeSet},
    ‖((applySimultaneousCommit st P.σ η V F).siteWdiag i.1) ^ 2 - (st.siteWdiag i.1) ^ 2‖ ≤
      wC P C_out * st.t ^ (Freedman.sPar / 2) := by
  set st' := applySimultaneousCommit st P.σ η V F with hst'
  intro i
  have hi := i.2
  have hiA := surv_sub (P := P) (η := η) (F := F) hi
  have hs := applySimultaneousCommit_site_surv st P.σ η V F hi
  set x := st.t ^ (Freedman.sPar / 2) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg R.t_pos.le _
  have hx1 : x ≤ 1 := R.s_half_le1
  have hd := (dC_pos R.C_out_nn).le
  have hD := (diagC_pos P).le
  have hCA := CA_nonneg P
  have hch : ‖st'.fullRes i.1 i.1 - st.fullRes i.1 i.1‖ ≤ dC C_out * x := R.diag_change hi
  have hA := (R.leg.A_bounds i.1 hiA).2.1
  by_cases hk : (st.site i.1).kind = .coupled
  · have hk' : (st'.site i.1).kind = .coupled := hs.2.2.1.trans hk
    have h1 : st'.siteWdiag i.1 = st'.siteU i.1 := by
      unfold GlobalStageState.siteWdiag; rw [ite_eq_left hk']
    have h2 : st.siteWdiag i.1 = 0 := by
      unfold GlobalStageState.siteWdiag; rw [ite_eq_left hk]; exact R.leg.exact_reset i.1 hiA
    rw [h1, h2, zero_pow two_ne_zero, sub_zero, norm_pow]
    have h3 : ‖st'.siteU i.1‖ ^ 2 ≤ (lagC P C_out * x) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (R.lag_le hi) 2
    have h4 : (lagC P C_out * x) ^ 2 = P.C_A ^ 2 * dC C_out ^ 2 * (x * x) := by unfold lagC; ring
    have h5 : x * x ≤ x := mul_le_of_le_one_left hx0 hx1
    have h6 : wC P C_out * x = P.C_A ^ 2 * dC C_out ^ 2 * x +
        (dC C_out + 2 * dC C_out * P.C_A ^ 2 * diagC P) * x := by unfold wC; ring
    rw [h4] at h3
    have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ P.C_A ^ 2 * dC C_out ^ 2)
    have h8 : 0 ≤ (dC C_out + 2 * dC C_out * P.C_A ^ 2 * diagC P) * x := by positivity
    linarith
  · have hk' : ¬ (st'.site i.1).kind = .coupled := fun h => hk (hs.2.2.1.symm.trans h)
    have hAe : st.siteA i.1 = ((st.site i.1).ℓ : ℂ) := by
      unfold GlobalStageState.siteA; rw [ite_eq_right hk]
    have h1 : st'.siteWdiag i.1 = st.siteA i.1 * st'.fullRes i.1 i.1 := by
      unfold GlobalStageState.siteWdiag; rw [ite_eq_right hk', hs.2.2.2.2.1, hAe]
    have h2 : st.siteWdiag i.1 = st.siteA i.1 * st.fullRes i.1 i.1 := by
      unfold GlobalStageState.siteWdiag; rw [ite_eq_right hk, hAe]
    have h3 : (st.siteA i.1 * st'.fullRes i.1 i.1) ^ 2 - (st.siteA i.1 * st.fullRes i.1 i.1) ^ 2 =
        st.siteA i.1 ^ 2 * ((st'.fullRes i.1 i.1 - st.fullRes i.1 i.1) *
          (st'.fullRes i.1 i.1 + st.fullRes i.1 i.1)) := by ring
    rw [h1, h2, h3, norm_mul, norm_mul, norm_pow]
    have h4 : ‖st'.fullRes i.1 i.1 + st.fullRes i.1 i.1‖ ≤ 2 * diagC P + dC C_out := by
      have a1 := R.post_diag_le hi
      have a2 := pre_diag_le R.leg hiA
      exact (norm_add_le _ _).trans (by linarith)
    calc ‖st.siteA i.1‖ ^ 2 * (‖st'.fullRes i.1 i.1 - st.fullRes i.1 i.1‖ *
          ‖st'.fullRes i.1 i.1 + st.fullRes i.1 i.1‖)
        ≤ P.C_A ^ 2 * (dC C_out * x * (2 * diagC P + dC C_out)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 2)
            (mul_le_mul hch h4 (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ ≤ _ := by
          have : wC P C_out * x = P.C_A ^ 2 * (dC C_out * x * (2 * diagC P + dC C_out)) +
              dC C_out * x := by unfold wC; ring
          have h5 : 0 ≤ dC C_out * x := by positivity
          linarith

/-- `|F_ij|` off the diagonal. -/
lemma activeF_off {S : GlobalStageState H.L} (hS : 0 ≤ S.t) {CA : ℝ} (hCA : 0 ≤ CA)
    (hA : ∀ i ∈ S.activeSet, ‖S.siteA i‖ ≤ CA) (i j : {x // x ∈ S.activeSet}) (hij : i ≠ j) :
    S.activeF i j ≤ CA ^ 2 * (S.t * ‖S.fullRes i.1 j.1‖ ^ 2) := by
  have _ := R.t_pos
  unfold GlobalStageState.activeF GlobalStageState.activeK
  rw [ite_eq_right hij, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hS]
  have h1 : ‖S.siteA i.1‖ * ‖S.siteA j.1‖ ≤ CA * CA :=
    mul_le_mul (hA i.1 i.2) (hA j.1 j.2) (norm_nonneg _) hCA
  calc S.t * ‖S.siteA i.1‖ * ‖S.fullRes i.1 j.1‖ ^ 2 * ‖S.siteA j.1‖
      = ‖S.siteA i.1‖ * ‖S.siteA j.1‖ * (S.t * ‖S.fullRes i.1 j.1‖ ^ 2) := by ring
    _ ≤ CA * CA * (S.t * ‖S.fullRes i.1 j.1‖ ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

lemma post_A_le {i : Torus3D H.L} (hi : i ∈ (applySimultaneousCommit st P.σ η V F).activeSet) :
    ‖(applySimultaneousCommit st P.σ η V F).siteA i‖ ≤ P.C_A := by
  rw [applySimultaneousCommit_siteA_surv st P.σ η V F hi]
  exact (R.leg.A_bounds i (surv_sub hi)).2.1

/-- Row sum of `F` after the commit. -/
theorem post_row_F :
    ∀ i : {x // x ∈ (applySimultaneousCommit st P.σ η V F).activeSet},
    ∑ j : {x // x ∈ (applySimultaneousCommit st P.σ η V F).activeSet},
      (if j = i then (0 : ℝ) else (applySimultaneousCommit st P.σ η V F).activeF i j) ≤ fC P C_out := by
  set st' := applySimultaneousCommit st P.σ η V F with hst'
  intro i
  have ht := R.t_pos
  have hC := locC_nonneg R.C_out_nn
  have h1 : ∀ j : {x // x ∈ st'.activeSet}, (if j = i then (0 : ℝ) else st'.activeF i j) ≤
      P.C_A ^ 2 * (st.t * ‖st'.fullRes i.1 j.1‖ ^ 2) := fun j => by
    split_ifs with h
    · positivity
    · exact R.activeF_off (S := st') ht.le (CA_nonneg P) (fun k hk => R.post_A_le hk) i j (Ne.symm h)
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_coe_sort st'.activeSet (fun j => ‖st'.fullRes i.1 j‖ ^ 2)]
  unfold fC
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h2 : ∑ j ∈ st'.activeSet, ‖st'.fullRes i.1 j‖ ^ 2 ≤ 2 * ∑ j ∈ st.activeSet, ‖st.fullRes i.1 j‖ ^ 2 +
      2 * ∑ j ∈ st'.activeSet, ‖st'.fullRes i.1 j - st.fullRes i.1 j‖ ^ 2 := by
    calc _ ≤ ∑ j ∈ st'.activeSet, (2 * ‖st.fullRes i.1 j‖ ^ 2 +
          2 * ‖st'.fullRes i.1 j - st.fullRes i.1 j‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => norm_sq_split _ _
      _ = 2 * ∑ j ∈ st'.activeSet, ‖st.fullRes i.1 j‖ ^ 2 +
          2 * ∑ j ∈ st'.activeSet, ‖st'.fullRes i.1 j - st.fullRes i.1 j‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
          have := Finset.sum_le_sum_of_subset_of_nonneg
            (surv_sub (st := st) (P := P) (η := η) (V := V) (F := F))
            (f := fun j => ‖st.fullRes i.1 j‖ ^ 2) fun _ _ _ => by positivity
          linarith
  have h3 := pre_ward R.leg (surv_sub (P := P) (η := η) (F := F) i.2)
  have h4 := R.h1_row_sq i.2
  have h5 : st.t ^ Freedman.sPar ≤ 1 :=
    Real.rpow_le_one ht.le R.t_le1 (by unfold Freedman.sPar; norm_num)
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * locC C_out + 2)
  have h7 := mul_le_mul_of_nonneg_left h2 ht.le
  linarith

lemma fourth_root {x y : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) {c : ℝ} (hc : 0 ≤ c) (h : x ≤ c * y ^ 4) :
    x ^ (1 / 4 : ℝ) ≤ c ^ (1 / 4 : ℝ) * y := by
  have _ := R.t_pos
  have h1 := Real.rpow_le_rpow hx h (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rwa [Real.mul_rpow hc (by positivity), ← Real.rpow_natCast y 4, ← Real.rpow_mul hy,
    show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h1

/-- Far part of the weighted defect. -/
theorem far_defect :
    ∀ i : {x // x ∈ (applySimultaneousCommit st P.σ η V F).activeSet},
    (∑ j ∈ (Finset.univ.filter fun j : {x // x ∈ (applySimultaneousCommit st P.σ η V F).activeSet} =>
        (torusL1Dist H.L i.1 j.1 : ℝ) ≤ st.t ^ (-3 : ℝ))ᶜ,
      (if j = i then (0 : ℝ) else (applySimultaneousCommit st P.σ η V F).activeF i j *
        ‖(applySimultaneousCommit st P.σ η V F).siteU j.1‖ ^ 2)) ≤
      P.C_A ^ 4 * dC C_out ^ 2 * st.t ^ ((60 / 100 : ℝ) * Freedman.deltaPar) := by
  classical
  set st' := applySimultaneousCommit st P.σ η V F with hst'
  intro i
  have ht := R.t_pos
  have ht1 := R.t_le1
  have hc := R.c_pos
  have hν : 0 < st.t ^ 2 := by positivity
  have hd := (dC_pos R.C_out_nn).le
  have hCA := CA_nonneg P
  obtain ⟨-, -, hdec⟩ := R.decay_post
  have hU : ∀ j ∈ st'.activeSet, ‖st'.siteU j‖ ^ 2 ≤ P.C_A ^ 2 * dC C_out ^ 2 := fun j hj => by
    have h1 := (R.lag_le hj).trans (mul_le_of_le_one_right (lagC_nonneg P R.C_out_nn) R.s_half_le1)
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_of_eq ?_)
    unfold lagC; ring
  set g := 6 / cDamp P st.t with hg
  have hg0 : 0 < g := by positivity
  have hpt : ∀ j ∈ (Finset.univ.filter fun j : {x // x ∈ st'.activeSet} =>
      (torusL1Dist H.L i.1 j.1 : ℝ) ≤ st.t ^ (-3 : ℝ))ᶜ,
      (if j = i then (0 : ℝ) else st'.activeF i j * ‖st'.siteU j.1‖ ^ 2) ≤
        P.C_A ^ 4 * dC C_out ^ 2 * (g ^ 2 * Real.exp (-(1 / (2 * st.t)))) *
          Real.exp (-(st.t ^ 2 * dR i.1 j.1)) := fun j hj => by
    have hdist : st.t ^ (-3 : ℝ) < dR i.1 j.1 := by
      by_contra h
      exact (Finset.mem_compl.1 hj) (Finset.mem_filter.2 ⟨Finset.mem_univ j, not_lt.1 h⟩)
    split_ifs with h
    · positivity
    · have h1 := R.activeF_off (S := st') ht.le hCA (fun k hk => R.post_A_le hk) i j (Ne.symm h)
      have h2 : ‖st'.fullRes i.1 j.1‖ ^ 2 ≤ g ^ 2 *
          (Real.exp (-(1 / (2 * st.t))) * Real.exp (-(st.t ^ 2 * dR i.1 j.1))) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) (hdec i.1 i.2 j.1 j.2) 2).trans ?_
        rw [mul_pow, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
        have h3 : st.t ^ 2 * st.t ^ (-3 : ℝ) = 1 / st.t := by
          rw [← Real.rpow_natCast st.t 2, ← Real.rpow_add ht]; norm_num [Real.rpow_neg_one]
        have h4 := mul_le_mul_of_nonneg_left hdist.le hν.le
        have h5 : 1 / (2 * st.t) = 1 / st.t / 2 := by field_simp
        have h6 : 0 < 1 / st.t := by positivity
        rw [h5]; linarith
      have h7 : st'.t * ‖st'.fullRes i.1 j.1‖ ^ 2 ≤ 1 * (g ^ 2 *
          (Real.exp (-(1 / (2 * st.t))) * Real.exp (-(st.t ^ 2 * dR i.1 j.1)))) :=
        mul_le_mul ht1 h2 (sq_nonneg _) zero_le_one
      calc _ ≤ P.C_A ^ 2 * (1 * (g ^ 2 *
            (Real.exp (-(1 / (2 * st.t))) * Real.exp (-(st.t ^ 2 * dR i.1 j.1))))) *
              (P.C_A ^ 2 * dC C_out ^ 2) :=
            mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h7 (sq_nonneg _))) (hU j.1 j.2)
              (sq_nonneg _) (by positivity)
        _ = _ := by ring
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum]
  have hsum : ∑ j ∈ (Finset.univ.filter fun j : {x // x ∈ st'.activeSet} =>
      (torusL1Dist H.L i.1 j.1 : ℝ) ≤ st.t ^ (-3 : ℝ))ᶜ, Real.exp (-(st.t ^ 2 * dR i.1 j.1)) ≤
      Zsum (st.t ^ 2) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => (Real.exp_pos _).le).trans ?_
    rw [Finset.sum_coe_sort st'.activeSet (fun j => Real.exp (-(st.t ^ 2 * dR i.1 j)))]
    exact expSum_le_Zsum hν _ _
  have hZ := (Zsum_pos hν).le
  have htail := R.tail
  unfold RowTail at htail
  have h8 : g ^ 2 * Real.exp (-(1 / (2 * st.t))) * Zsum (st.t ^ 2) ≤ st.t ^ (10 : ℕ) := by
    refine le_trans ?_ htail
    have h9 : 0 ≤ 2 / st.t ^ 2 := by positivity
    have h10 : 0 ≤ g ^ 2 * Real.exp (-(1 / (2 * st.t))) := by positivity
    calc _ ≤ g ^ 2 * Real.exp (-(1 / (2 * st.t))) * ((1 + Zsum (st.t ^ 2)) * (1 + 2 / st.t ^ 2)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hZ h9]) h10
      _ = _ := by ring
  have h11 : st.t ^ (10 : ℕ) ≤ st.t ^ ((60 / 100 : ℝ) * Freedman.deltaPar) :=
    pow_le_rpow_small ht ht1 (by unfold Freedman.deltaPar; norm_num)
  calc _ ≤ P.C_A ^ 4 * dC C_out ^ 2 * (g ^ 2 * Real.exp (-(1 / (2 * st.t)))) * Zsum (st.t ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = P.C_A ^ 4 * dC C_out ^ 2 * (g ^ 2 * Real.exp (-(1 / (2 * st.t))) * Zsum (st.t ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h8.trans h11) (by positivity)

/-- **Shifted cap, fourth sum and weighted defect after the commit**.
`κ₀`, `ρ₀` are the caps before the commit. -/
theorem fields_basic {κ₀ ρ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hB : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + st.activeK)) ρ₀)
    (hH : ∀ i : {x // x ∈ st.activeSet},
      st.activeRowFourthSum i ≤ κ₀ * st.t ^ (1 + Freedman.deltaPar))
    (hsm : (κ₀ ^ (1 / 4 : ℝ) + P.C_A * l4C C_out * st.t ^ (Freedman.sPar / 2)) ^ 4 ≤ 2) :
    Traces.OpNormLe (((1 : ℂ) / 2) • (1 + (applySimultaneousCommit st P.σ η V F).activeK))
      (ρ₀ + capC P C_out * st.t ^ (Freedman.sPar / 2)) ∧
    (∀ i : {x // x ∈ (applySimultaneousCommit st P.σ η V F).activeSet},
      (applySimultaneousCommit st P.σ η V F).activeRowFourthSum i ≤
        (κ₀ ^ (1 / 4 : ℝ) + P.C_A * l4C C_out * st.t ^ (Freedman.sPar / 2)) ^ 4 *
          st.t ^ (1 + Freedman.deltaPar)) ∧
    (∀ i : {x // x ∈ (applySimultaneousCommit st P.σ η V F).activeSet},
      (applySimultaneousCommit st P.σ η V F).activeWeightedDefect i ≤
        defC P C_out * st.t ^ ((60 / 100 : ℝ) * Freedman.deltaPar)) := by
  classical
  have ht := R.t_pos
  have ht1 := R.t_le1
  have hC := locC_nonneg R.C_out_nn
  have hCA := CA_nonneg P
  have hd := (dC_pos R.C_out_nn).le
  have hw := wC_nonneg P R.C_out_nn
  set x := st.t ^ (Freedman.sPar / 2) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg ht.le _
  have hx1 : x ≤ 1 := R.s_half_le1
  have hl2 : 0 ≤ l2C C_out := Real.sqrt_nonneg _
  have hrB : 0 ≤ rowB P := Real.sqrt_nonneg _
  have hxsq : x ^ 2 = st.t ^ Freedman.sPar := by
    rw [hx, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul ht.le]; congr 1; push_cast; ring
  have hT4 : (st.t ^ (1 + Freedman.deltaPar)) ^ (1 / 4 : ℝ) = st.t ^ ((1 + Freedman.deltaPar) / 4) := by
    rw [← Real.rpow_mul ht.le]; congr 1; ring
  have hT0 : 0 ≤ st.t ^ (1 + Freedman.deltaPar) := Real.rpow_nonneg ht.le _
  have hy0 : 0 ≤ st.t ^ ((1 + Freedman.deltaPar) / 4) := Real.rpow_nonneg ht.le _
  have hy4 : (st.t ^ ((1 + Freedman.deltaPar) / 4)) ^ 4 = st.t ^ (1 + Freedman.deltaPar) := by
    rw [← Real.rpow_natCast (_ ^ _) 4, ← Real.rpow_mul ht.le]; congr 1; push_cast; ring
  have hHeq : ((κ₀ * st.t ^ (1 + Freedman.deltaPar)) ^ (1 / 4 : ℝ) +
      P.C_A * (l4C C_out * (x * st.t ^ ((1 + Freedman.deltaPar) / 4)))) ^ 4 =
      (κ₀ ^ (1 / 4 : ℝ) + P.C_A * l4C C_out * x) ^ 4 * st.t ^ (1 + Freedman.deltaPar) := by
    rw [Real.mul_rpow hκ₀ hT0, hT4, ← hy4, ← mul_pow]; congr 1; ring
  have hmain := commit_survivor_K_fourth_and_defect P H η st R.leg V F R.decay_post.2.1
    (B_h := rowB P) (ε₂ := l2C C_out * x)
    (ε₄ := l4C C_out * (x * st.t ^ ((1 + Freedman.deltaPar) / 4)))
    (ε_diag := wC P C_out * x) (H_pre1 := κ₀ * st.t ^ (1 + Freedman.deltaPar)) (ρ_pre1 := ρ₀)
    (C_F := fC P C_out) (A_max := P.C_A * (2 * locC C_out)) (C_a := P.C_A ^ 2 * locC C_out)
    (C_b := P.C_A * (locC C_out + 1))
    (ε_S_far := P.C_A ^ 4 * dC C_out ^ 2 * st.t ^ ((60 / 100 : ℝ) * Freedman.deltaPar))
    (H_comm := (κ₀ ^ (1 / 4 : ℝ) + P.C_A * l4C C_out * x) ^ 4 * st.t ^ (1 + Freedman.deltaPar))
    hrB (by positivity) (by positivity) (fC_nonneg P R.C_out_nn) (by positivity) (by positivity)
    (by positivity) ht1 hB hH
    (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) R.post_row_F
    (fun i => ⟨R.far_defect i, ?_⟩) hHeq.le (mul_le_mul_of_nonneg_right hsm hT0) R.wdiag_change
  · obtain ⟨-, h2, h3, h4⟩ := hmain
    refine ⟨⟨by have := hB.1; have := capC_nonneg P R.C_out_nn; positivity, fun v => ?_⟩, h3, fun i => ?_⟩
    · refine (h2.2 v).trans (mul_le_mul_of_nonneg_right ?_ (Traces.vecNorm_nonneg _))
      have h5 : l2C C_out * x * (2 * rowB P + l2C C_out * x) ≤
          l2C C_out * (2 * rowB P + l2C C_out) * x := by
        have h6 : l2C C_out * x * (l2C C_out * x) ≤ l2C C_out * x * l2C C_out :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hl2 hx1) (by positivity)
        nlinarith
      have h7 : st.t * (wC P C_out * x) ≤ 1 * (wC P C_out * x) :=
        mul_le_mul_of_nonneg_right ht1 (by positivity)
      have h8 := mul_le_mul_of_nonneg_left h5 (sq_nonneg P.C_A)
      have h9 : capC P C_out * x = P.C_A ^ 2 * (l2C C_out * (2 * rowB P + l2C C_out) * x) +
          wC P C_out * x := by unfold capC; ring
      have h10 : 0 ≤ wC P C_out * x := by positivity
      linarith
    · refine (h4 i).trans (le_of_eq ?_)
      unfold defC; ring
  · -- row square before
    have h1 := pre_ward R.leg (surv_sub (P := P) (η := η) (F := F) hi)
    refine Real.sqrt_le_sqrt (le_trans (mul_le_mul_of_nonneg_left ?_ ht.le) h1)
    exact Finset.sum_le_sum_of_subset_of_nonneg (surv_sub (P := P) (η := η) (F := F))
      fun _ _ _ => by positivity
  · have h1 := R.h1_row_sq hi
    rw [← hxsq] at h1
    refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hx0]; rfl
  · have h1 := R.row_four hi
    exact R.fourth_root (y := x * st.t ^ ((1 + Freedman.deltaPar) / 4)) (by positivity)
      (by positivity) (by positivity) h1
  · refine (R.diag_change hi).trans (mul_le_mul_of_nonneg_right ?_ hx0)
    have h1 := (diagC_pos P).le
    have h2 : 0 ≤ P.C_A ^ 2 * (2 * diagC P + dC C_out) := by positivity
    change dC C_out ≤ dC C_out * (1 + P.C_A ^ 2 * (2 * diagC P + dC C_out))
    nlinarith
  · obtain ⟨a, b, hab, ha, hasum, hb⟩ := R.diag_split i.1
    have hAj : ∀ j : {x // x ∈ (applySimultaneousCommit st P.σ η V F).activeSet},
        ‖st.siteA j.1‖ ≤ P.C_A := fun j =>
      (R.leg.A_bounds j.1 (surv_sub (P := P) (η := η) (F := F) j.2)).2.1
    refine ⟨fun j => st.siteA j.1 * a j.1, fun j => st.siteA j.1 * b j.1, fun j _ => ?_, fun j _ => ?_,
      ?_, fun j hj => ?_⟩
    · rw [applySimultaneousCommit_siteU_surv st P.σ η V F j.2
        (R.leg.exact_reset j.1 (surv_sub (P := P) (η := η) (F := F) j.2)), hab j.1]
      ring
    · dsimp only; rw [norm_mul]; exact mul_le_mul (hAj j) (ha j.1) (norm_nonneg _) hCA
    · calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j : {x // x ∈
              (applySimultaneousCommit st P.σ η V F).activeSet} =>
              (torusL1Dist H.L i.1 j.1 : ℝ) ≤ st.t ^ (-3 : ℝ)), P.C_A ^ 2 * ‖a j.1‖ ^ 2 :=
            Finset.sum_le_sum fun j _ => by
              dsimp only; rw [norm_mul, mul_pow]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hAj j) 2)
                (sq_nonneg _)
        _ = P.C_A ^ 2 * ∑ j ∈ (applySimultaneousCommit st P.σ η V F).activeSet.filter
              (fun j => dR i.1 j ≤ st.t ^ (-3 : ℝ)), ‖a j‖ ^ 2 := by
            rw [← Finset.mul_sum]; congr 1
            rw [Finset.sum_filter, Finset.sum_filter,
              ← Finset.sum_coe_sort (applySimultaneousCommit st P.σ η V F).activeSet]
            rfl
        _ ≤ P.C_A ^ 2 * (locC C_out * st.t ^ (-(1 : ℝ) + Freedman.ePar - Freedman.nuPar)) :=
            mul_le_mul_of_nonneg_left hasum (sq_nonneg _)
        _ = _ := by ring
    · dsimp only; rw [norm_mul, mul_assoc]
      exact mul_le_mul (hAj j) (hb j.1 j.2 (Finset.mem_filter.1 hj).2) (norm_nonneg _) hCA

/-- **The lag in the norm `B₊`.** -/
theorem bPlus_commit
    (hD : ∀ i : {x // x ∈ (applySimultaneousCommit st P.σ η V F).activeSet},
      (applySimultaneousCommit st P.σ η V F).activeWeightedDefect i ≤
        defC P C_out * st.t ^ ((60 / 100 : ℝ) * Freedman.deltaPar)) :
    ResetGeom.ResetParams.weightedBPlus (applySimultaneousCommit st P.σ η V F).activeF st.t
        (fun i : {x // x ∈ (applySimultaneousCommit st P.σ η V F).activeSet} =>
          (applySimultaneousCommit st P.σ η V F).siteU i.1) ≤
      psiC P C_out * st.t ^ ((30 / 100 : ℝ) * Freedman.deltaPar) := by
  classical
  set st' := applySimultaneousCommit st P.σ η V F with hst'
  have ht := R.t_pos
  have ht1 := R.t_le1
  have hCA := CA_nonneg P
  have hd := (dC_pos R.C_out_nn).le
  have hD0 := (diagC_pos P).le
  have hL := lagC_nonneg P R.C_out_nn
  have hdf := defC_nonneg P R.C_out_nn
  set z := st.t ^ ((30 / 100 : ℝ) * Freedman.deltaPar) with hz
  have hz0 : 0 ≤ z := Real.rpow_nonneg ht.le _
  have hz2 : z ^ 2 = st.t ^ ((60 / 100 : ℝ) * Freedman.deltaPar) := by
    rw [hz, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul ht.le]; congr 1; push_cast; ring
  have htz : st.t ≤ z ^ 2 := by
    rw [hz2]
    calc st.t = st.t ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by unfold Freedman.deltaPar; norm_num)
  have hsz : Real.sqrt st.t ≤ z := Real.sqrt_le_iff.2 ⟨hz0, htz⟩
  have hU : ∀ i ∈ st'.activeSet, ‖st'.siteU i‖ ≤ lagC P C_out := fun i hi =>
    (R.lag_le hi).trans (mul_le_of_le_one_right hL R.s_half_le1)
  have hnorm : ‖(fun i : {x // x ∈ st'.activeSet} => st'.siteU i.1)‖ ≤ lagC P C_out :=
    (pi_norm_le_iff_of_nonneg hL).2 fun i => hU i.1 i.2
  have hlast : Real.sqrt st.t * ‖(fun i : {x // x ∈ st'.activeSet} => st'.siteU i.1)‖ ≤
      z * lagC P C_out := mul_le_mul hsz hnorm (norm_nonneg _) hz0
  set W := lagC P C_out ^ 2 + (P.C_A * (diagC P + dC C_out)) ^ 2 with hW
  have hW0 : 0 ≤ W := by positivity
  have hpsi : psiC P C_out * z = Real.sqrt (defC P C_out + W * lagC P C_out ^ 2) * z +
      z * lagC P C_out := by unfold psiC; ring
  rw [hpsi, ResetGeom.ResetParams.weightedBPlus_le_iff _ _ _
    (by have := mul_nonneg (Real.sqrt_nonneg (defC P C_out + W * lagC P C_out ^ 2)) hz0; linarith)]
  intro i
  have hsum : ∑ j, st'.activeF i j * ‖st'.siteU j.1‖ ^ 2 =
      st'.activeWeightedDefect i + st'.activeF i i * ‖st'.siteU i.1‖ ^ 2 := by
    unfold GlobalStageState.activeWeightedDefect
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    congr 1
    rw [← Finset.sum_erase_add (a := i) (f := fun j => if j = i then (0 : ℝ) else _) _
      (Finset.mem_univ i)]
    simp only [↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  have hFii : st'.activeF i i ≤ st.t * W := by
    have h1 : st'.activeF i i = st'.t * ‖st'.siteWdiag i.1‖ ^ 2 := by
      unfold GlobalStageState.activeF GlobalStageState.activeK
      rw [ite_eq_left rfl, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ st'.t from ht.le)]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ ht.le
    unfold GlobalStageState.siteWdiag
    split_ifs with hk
    · have := pow_le_pow_left₀ (norm_nonneg _) (hU i.1 i.2) 2
      have h2 : 0 ≤ (P.C_A * (diagC P + dC C_out)) ^ 2 := sq_nonneg _
      linarith
    · have hAe : st'.siteA i.1 = ((st'.site i.1).ℓ : ℂ) := by
        unfold GlobalStageState.siteA; rw [ite_eq_right hk]
      rw [← hAe, norm_mul]
      have h3 := pow_le_pow_left₀ (by positivity)
        (mul_le_mul (R.post_A_le i.2) (R.post_diag_le i.2) (norm_nonneg _) hCA) 2
      have h2 : 0 ≤ lagC P C_out ^ 2 := sq_nonneg _
      linarith
  have htot : ∑ j, st'.activeF i j * ‖st'.siteU j.1‖ ^ 2 ≤
      (defC P C_out + W * lagC P C_out ^ 2) * z ^ 2 := by
    rw [hsum]
    have h1 := hD i
    rw [← hz2] at h1
    have h2 : st'.activeF i i * ‖st'.siteU i.1‖ ^ 2 ≤ (st.t * W) * lagC P C_out ^ 2 :=
      mul_le_mul hFii (pow_le_pow_left₀ (norm_nonneg _) (hU i.1 i.2) 2) (sq_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_right htz (by positivity : 0 ≤ W * lagC P C_out ^ 2)
    nlinarith
  have hroot : Real.sqrt (∑ j, st'.activeF i j * ‖st'.siteU j.1‖ ^ 2) ≤
      Real.sqrt (defC P C_out + W * lagC P C_out ^ 2) * z := by
    refine (Real.sqrt_le_sqrt htot).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hz0]
  linarith

/-- **Spatial decay after the commit**, with loss `C_A (dC) t^(s/2)`. -/
theorem spatial_commit {Csp : ℝ}
    (hsp : ∀ i ∈ st.activeSet, ∀ j ∈ st.activeSet, i ≠ j → st.activeOffDiagWnorm i j ≤
      Csp * (1 + (torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar)) (hCsp : 0 ≤ Csp)
    {i j : Torus3D H.L} (hi : i ∈ (applySimultaneousCommit st P.σ η V F).activeSet)
    (hj : j ∈ (applySimultaneousCommit st P.σ η V F).activeSet) (hij : i ≠ j) :
    (applySimultaneousCommit st P.σ η V F).activeOffDiagWnorm i j ≤
      (Csp + P.C_A * dC C_out * st.t ^ (Freedman.sPar / 2)) *
        (1 + (torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar) := by
  set st' := applySimultaneousCommit st P.σ η V F with hst'
  have ht := R.t_pos
  have ht1 := R.t_le1
  have hCA := CA_nonneg P
  have hd := (dC_pos R.C_out_nn).le
  have hC := locC_nonneg R.C_out_nn
  have hiA := surv_sub (P := P) (η := η) (F := F) hi
  have hjA := surv_sub (P := P) (η := η) (F := F) hj
  set x := st.t ^ (Freedman.sPar / 2) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg ht.le _
  have hβ0 : 0 ≤ Freedman.betaPar := by unfold Freedman.betaPar; norm_num
  have hβ1 : Freedman.betaPar ≤ 1 := by unfold Freedman.betaPar; norm_num
  have hd0 := dR_nonneg i j
  -- the weight of the `ℓ¹` distance is smaller
  have hdist : (1 + dR i j) ^ (-Freedman.betaPar) ≤
      (1 + (torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (by unfold dR; have := torusLinfDist_le_torusL1Dist i j
          have h : (torusLinfDist H.L i j : ℝ) ≤ (torusL1Dist H.L i j : ℝ) := by exact_mod_cast this
          linarith) (by linarith)
  have hw0 : 0 < (1 + dR i j) ^ Freedman.betaPar := by positivity
  have hsq : Real.sqrt ‖st.siteA i‖ * Real.sqrt ‖st.siteA j‖ ≤ P.C_A := by
    calc _ ≤ Real.sqrt P.C_A * Real.sqrt P.C_A :=
          mul_le_mul (Real.sqrt_le_sqrt (R.leg.A_bounds i hiA).2.1)
            (Real.sqrt_le_sqrt (R.leg.A_bounds j hjA).2.1) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = P.C_A := Real.mul_self_sqrt hCA
  have hW : st'.activeOffDiagWnorm i j =
      Real.sqrt ‖st.siteA i‖ * Real.sqrt ‖st.siteA j‖ * ‖st'.fullRes i j‖ := by
    unfold GlobalStageState.activeOffDiagWnorm
    rw [applySimultaneousCommit_siteA_surv st P.σ η V F hi,
      applySimultaneousCommit_siteA_surv st P.σ η V F hj]
    ring
  -- a bound of an entry through its weighted size
  have hconv : ∀ {y : ℝ}, 0 ≤ y → (1 + dR i j) ^ Freedman.betaPar * y ≤ dC C_out * x →
      P.C_A * y ≤ P.C_A * dC C_out * x * (1 + (torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar) :=
    fun {y} hy h => by
      have h1 : y ≤ dC C_out * x * (1 + dR i j) ^ (-Freedman.betaPar) := by
        rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hw0, mul_comm]; exact h
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
      calc P.C_A * y ≤ P.C_A * (dC C_out * x *
            (1 + (torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar)) := mul_le_mul_of_nonneg_left h2 hCA
        _ = _ := by ring
  have hinf0 : 0 ≤ (1 + (torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar) := by positivity
  rw [hW, add_mul]
  by_cases hnear : dR i j ≤ st.t ^ (-3 : ℝ)
  · have h1 := R.near_change hi hj hnear
    have h2 := hconv (norm_nonneg _) h1
    have h3 := hsp i hiA j hjA hij
    have h4 : st.activeOffDiagWnorm i j =
        Real.sqrt ‖st.siteA i‖ * Real.sqrt ‖st.siteA j‖ * ‖st.fullRes i j‖ := by
      unfold GlobalStageState.activeOffDiagWnorm; ring
    have h5 : ‖st'.fullRes i j‖ ≤ ‖st.fullRes i j‖ + ‖st'.fullRes i j - st.fullRes i j‖ := by
      calc _ = ‖st.fullRes i j + (st'.fullRes i j - st.fullRes i j)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    have hs0 : 0 ≤ Real.sqrt ‖st.siteA i‖ * Real.sqrt ‖st.siteA j‖ := by positivity
    have h6 := mul_le_mul_of_nonneg_left h5 hs0
    have h7 := mul_le_mul_of_nonneg_right hsq (norm_nonneg (st'.fullRes i j - st.fullRes i j))
    rw [mul_add, ← h4] at h6
    linarith
  · have hfar := not_le.1 hnear
    have hdec := R.decay_post.2.2 i hi j hj
    have hν : 0 < st.t ^ 2 / 2 := by positivity
    have hc := R.c_pos
    set g := 6 / cDamp P st.t with hg
    have hg0 : 0 < g := by positivity
    have hg1 : g ≤ 2 * g ^ 2 := by
      have h12 := R.small.entry.2.2.1
      have h1 : 1 / 2 ≤ g := by
        rw [hg, le_div_iff₀ hc]; change 1 / 2 * (st.t * (P.c_r / 2)) ≤ 6; linarith
      nlinarith
    have h1 := one_add_mul_exp_le hν hd0
    have h2 : (1 + dR i j) ^ Freedman.betaPar ≤ 1 + dR i j := by
      calc _ ≤ (1 + dR i j) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hβ1
        _ = _ := Real.rpow_one _
    have h3 : Real.exp (-(st.t ^ 2 / 2 * dR i j)) ≤ Real.exp (-(1 / (2 * st.t))) := by
      refine Real.exp_le_exp.2 ?_
      have h4 : st.t ^ 2 * st.t ^ (-3 : ℝ) = 1 / st.t := by
        rw [← Real.rpow_natCast st.t 2, ← Real.rpow_add ht]; norm_num [Real.rpow_neg_one]
      have h5 := mul_le_mul_of_nonneg_left hfar.le (by positivity : 0 ≤ st.t ^ 2)
      have h6 : 1 / (2 * st.t) = 1 / st.t / 2 := by field_simp
      rw [h6]; linarith
    have hZ := (Zsum_pos (show 0 < st.t ^ 2 by positivity)).le
    have htail := R.tail
    unfold RowTail at htail
    have h7 : (1 + dR i j) ^ Freedman.betaPar * ‖st'.fullRes i j‖ ≤ 2 * st.t ^ (10 : ℕ) := by
      calc _ ≤ (1 + dR i j) * (g * Real.exp (-(st.t ^ 2 * dR i j))) :=
            mul_le_mul h2 hdec (norm_nonneg _) (by positivity)
        _ = g * ((1 + dR i j) * Real.exp (-(2 * (st.t ^ 2 / 2) * dR i j))) := by
            rw [show 2 * (st.t ^ 2 / 2) = st.t ^ 2 by ring]; ring
        _ ≤ g * ((1 + 1 / (st.t ^ 2 / 2)) * Real.exp (-(1 / (2 * st.t)))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) hg0.le
        _ ≤ 2 * g ^ 2 * ((1 + 2 / st.t ^ 2) * Real.exp (-(1 / (2 * st.t)))) := by
            rw [show 1 / (st.t ^ 2 / 2) = 2 / st.t ^ 2 by field_simp]
            exact mul_le_mul_of_nonneg_right hg1 (by positivity)
        _ ≤ 2 * (g ^ 2 * (1 + Zsum (st.t ^ 2)) * (1 + 2 / st.t ^ 2) *
              Real.exp (-(1 / (2 * st.t)))) := by
            have h8 : 0 ≤ g ^ 2 * ((1 + 2 / st.t ^ 2) * Real.exp (-(1 / (2 * st.t)))) * Zsum (st.t ^ 2) := by
              positivity
            nlinarith
        _ ≤ _ := by linarith
    have h8 : 2 * st.t ^ (10 : ℕ) ≤ dC C_out * x := by
      have h9 : st.t ^ (10 : ℕ) ≤ x := pow_le_rpow_small ht ht1 (by unfold Freedman.sPar; norm_num)
      unfold dC; nlinarith [mul_nonneg hC hx0]
    have h9 := hconv (norm_nonneg _) (h7.trans h8)
    have h10 := mul_le_mul_of_nonneg_right hsq (norm_nonneg (st'.fullRes i j))
    have h11 : 0 ≤ Csp * (1 + (torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar) := by positivity
    linarith

end CommitRows

end

end Anderson3D.GapCRow
