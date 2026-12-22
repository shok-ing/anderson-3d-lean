import Anderson3D.AugSweepFin
import Anderson3D.DiffuMeas

/-!
# The errors of one stage when the clock is not small

The estimate of a sweep (`AugSweepOne`, `AugSweepTiles`) needs a clock below a threshold. Above every fixed threshold
only finitely many stages occur, and there a constant bound of all errors is enough. It uses no smallness of the errors
and no comparison of the two states.

* `BdryL C st`: as `BdryOK`, but `t C² ≤ 1` is replaced by `t |r_i|² ≤ 1` at the active sites. The proofs of `im_diag`,
  `ward`, `row` and `BdryL.start` follow those of `AugSweepData`.
* `bdryL_of_legal`: every legal stage boundary has it if `C_r λ ≤ 1`, with a constant from the scale parameters.
* `stageErrV_crude`: two states with `BdryL` satisfy `StageErrV` with the diagonal `0` and a constant from `C` and the
  number of shapes.
* **`run_crude`**: this for the finished run, at every stage, for every clock. **`run_large`**: the form with a lower
  bound of the clock.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Set Filter Topology
open Anderson3D Anderson3D.Operator Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapAL
open Anderson3D.Stage0Discharge Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry
open Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

section State

variable {L : ℕ} [NeZero L] {k : ℕ}

/-- A stage state; no smallness of the clock against the constant. -/
structure BdryL (C : ℝ) (st : GlobalStageState L) : Prop where
  one : 1 ≤ C
  hL : 3 ≤ L
  t0 : 0 < st.t
  tr : ∀ i ∈ st.activeSet, st.t * ‖(st.site i).rExact‖ ^ 2 ≤ 1
  inv : IsUnit st.fullOp.det
  reset : ∀ i ∈ st.activeSet, st.siteU i = 0
  r_im : ∀ i ∈ st.activeSet, C⁻¹ ≤ (st.site i).rExact.im
  r_norm : ∀ i ∈ st.activeSet, ‖(st.site i).rExact‖ ≤ C
  A_lo : ∀ i ∈ st.activeSet, C⁻¹ ≤ ‖st.siteA i‖
  A_hi : ∀ i ∈ st.activeSet, ‖st.siteA i‖ ≤ C

theorem bdryL_of_legal {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}
    (h : LegalStageBoundary P H η st) {C : ℝ} (hC : 1 ≤ C) (h1 : C⁻¹ ≤ P.c_r) (h2 : P.C_r ≤ C) (h3 : C⁻¹ ≤ P.c_A)
    (h4 : P.C_A ≤ C) (ht : P.C_r * H.lam ≤ 1) : BdryL C st where
  one := hC
  hL := by have := H.hL_ge8; omega
  t0 := by rw [h.t_eq]; exact H.clock_pos _
  tr i hi := by
    have hr : ‖(st.site i).rExact‖ ≤ P.C_r := (h.r_bounds i hi).2.2
    have hC0 : 0 ≤ P.C_r := (norm_nonneg _).trans hr
    have hl : 0 ≤ H.lam := Real.sqrt_nonneg _
    have e : st.t ≤ H.lam ^ 2 := by
      rw [h.t_eq, H.lam_sq]
      refine (GapC.clock_le_zero H _).trans_eq ?_
      unfold HorizonConfig.clock; rw [Replay.clockM_zero]
    calc _ ≤ H.lam ^ 2 * P.C_r ^ 2 := mul_le_mul e (pow_le_pow_left₀ (norm_nonneg _) hr 2) (sq_nonneg _) (sq_nonneg _)
      _ = (P.C_r * H.lam) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hC0 hl) ht
  inv := Matrix.isUnit_det_of_right_inverse h.inv_right
  reset := h.exact_reset
  r_im i hi := h1.trans (h.r_bounds i hi).1
  r_norm i hi := (h.r_bounds i hi).2.2.trans h2
  A_lo i hi := h3.trans (h.A_bounds i hi).1
  A_hi i hi := (h.A_bounds i hi).2.1.trans h4

namespace BdryL

variable {C : ℝ} {st : GlobalStageState L} (h : BdryL C st)

include h

lemma pos : 0 < C := by linarith [h.one]

/-- At the exact reset `|A|² Im G_xx ≤ 2 Im r`. -/
theorem im_diag {x : Torus3D L} (hx : x ∈ st.activeSet) :
    ‖st.siteA x‖ ^ 2 * (st.fullRes x x).im ≤ 2 * (st.site x).rExact.im := by
  have hC := h.pos
  have hA0 : st.siteA x ≠ 0 := fun h0 => by
    have := h.A_lo x hx; rw [h0, norm_zero] at this; exact absurd this (not_le.2 (inv_pos.2 hC))
  have hr0 : 0 < (st.site x).rExact.im := (inv_pos.2 hC).trans_le (h.r_im x hx)
  have hU := h.reset x hx
  have hAn : 0 < ‖st.siteA x‖ := norm_pos_iff.2 hA0
  by_cases hk : (st.site x).kind = .coupled
  · have hAe : st.siteA x = Replay.A_coupled (st.site x).a st.t (st.site x).rExact := ite_eq_left hk
    have hUe : st.siteU x = st.siteA x * st.fullRes x x - (st.site x).rExact := by
      unfold GlobalStageState.siteU Replay.U_coupled; rw [ite_eq_left hk, hAe]
    have hG : st.fullRes x x = (st.site x).rExact / st.siteA x := by
      rw [hUe, sub_eq_zero] at hU; rw [← hU]; field_simp
    have him : ((st.site x).rExact / st.siteA x).im =
        (1 + st.t * ‖(st.site x).rExact‖ ^ 2) * (st.site x).rExact.im / ‖st.siteA x‖ ^ 2 := by
      rw [hAe]; exact Replay.im_div_A_coupled _ _ _
    rw [hG, him, mul_div_cancel₀ _ (pow_ne_zero 2 hAn.ne')]
    refine mul_le_mul_of_nonneg_right ?_ hr0.le
    have := h.tr x hx
    linarith
  · have hAe : st.siteA x = ((st.site x).ℓ : ℂ) := ite_eq_right hk
    have hUe : st.siteU x = st.siteA x * st.fullRes x x - (st.site x).rExact / st.siteA x := by
      unfold GlobalStageState.siteU Replay.U_aux; rw [ite_eq_right hk, hAe]
    have h2 : (((st.site x).ℓ ^ 2 : ℝ) : ℂ) * st.fullRes x x = (st.site x).rExact := by
      rw [hUe, sub_eq_zero] at hU
      rw [eq_div_iff hA0, hAe] at hU
      rw [← hU]; push_cast; ring
    have h3 := congrArg Complex.im h2
    rw [Complex.im_ofReal_mul] at h3
    rw [hAe, Complex.norm_real, Real.norm_eq_abs, sq_abs, h3]
    linarith

/-- Ward identity at mass one. -/
lemma ward (x : Torus3D L) : (st.fullRes x x).im =
    ∑ y ∈ st.activeSet, st.t * (st.site y).rExact.im * ‖st.fullRes x y‖ ^ 2 := by
  have hm := MassState.matches_ofStage st
  have hop : (MassState.ofStage st).op = st.fullOp := by
    unfold MassState.op GlobalStageState.fullOp
    rw [show (MassState.ofStage st).diag = st.physDiag from funext hm.diag_eq]; rfl
  have h1 := GapALegalForm.ward_row h.hL (M := MassState.ofStage st) (by rw [hop]; exact h.inv) x
  rw [hm.res_eq, hm.act_eq] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  change 1 * st.t * (st.site j).rExact.im * _ = _; ring

/-- Rows of the Green matrix. -/
lemma row {x : Torus3D L} (hx : x ∈ st.activeSet) : st.t * ∑ y ∈ st.activeSet, ‖st.fullRes x y‖ ^ 2 ≤ 2 * C ^ 4 := by
  have hC := h.pos
  have h1 := h.im_diag hx
  rw [h.ward x] at h1
  have h2 : (st.site x).rExact.im ≤ C := (Complex.im_le_norm _).trans (h.r_norm x hx)
  have h3 : C⁻¹ * (st.t * ∑ y ∈ st.activeSet, ‖st.fullRes x y‖ ^ 2) ≤
      ∑ y ∈ st.activeSet, st.t * (st.site y).rExact.im * ‖st.fullRes x y‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    calc _ = st.t * C⁻¹ * ‖st.fullRes x y‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.r_im y hy) h.t0.le) (sq_nonneg _)
  set S := st.t * ∑ y ∈ st.activeSet, ‖st.fullRes x y‖ ^ 2
  have hS : 0 ≤ S := mul_nonneg h.t0.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h4 : C⁻¹ ^ 2 * (C⁻¹ * S) ≤ 2 * C :=
    (mul_le_mul (pow_le_pow_left₀ (inv_pos.2 hC).le (h.A_lo x hx) 2) h3 (by positivity) (sq_nonneg _)).trans
      (h1.trans (by linarith))
  calc S = C ^ 3 * (C⁻¹ ^ 2 * (C⁻¹ * S)) := by field_simp
    _ ≤ C ^ 3 * (2 * C) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

end BdryL

/-- **`StartData` from a legal state with `t |r|² ≤ 1`.** -/
theorem BdryL.start {C : ℝ} {st : GlobalStageState L} (h : BdryL C st) {κ : ℂ →+* ℂ} (iso : ∀ z, ‖κ z‖ = ‖z‖)
    (sh : Fin k → Diffu.Shape) {V : Torus3D L → ℂ} (hV : ∀ x, ‖V x‖ ≤ 1) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 4) :
    StartData (recOf st).a (obsN κ (recOf st) st.t) (obsB κ (recOf st) sh st.t) (obsC κ (recOf st) sh st.t) st.activeSet V w
      (wP st) (cSt k C) := by
  have hC := h.pos
  have hp := padded_recOf h.hL st
  have ht := h.t0
  have hrow : ∀ i, ∑ j, ‖obsK κ (recOf st) sh st.t i j‖ ≤ cSt k C := fun i => by
    refine (obsK_row sh hp iso ht.le (β := 2 * C ^ 4) (by positivity) (fun x hx => ?_) i).trans (le_of_eq (by unfold cSt; ring))
    refine le_trans (le_of_eq ?_) (h.row hx)
    refine congrArg _ (Finset.sum_congr rfl fun y hy => ?_)
    rw [recOf_g st hx hy]
  have hsymC : ∀ m m', obsC κ (recOf st) sh st.t m m' = obsC κ (recOf st) sh st.t m' m := fun m m' => by
    have h1 := obsK_eq (κ := κ) (t := st.t) sh hp (Sum.inr m) (Sum.inr m')
    have h2 := obsK_eq (κ := κ) (t := st.t) sh hp (Sum.inr m') (Sum.inr m)
    rw [hh_symm sh hp.symm] at h1
    exact (h1.trans (if_congr and_comm rfl rfl)).trans h2.symm
  have hcol : ∀ m, (∑ x, ‖obsB κ (recOf st) sh st.t x m‖) + ∑ m', ‖obsC κ (recOf st) sh st.t m m'‖ ≤ cSt k C := fun m => by
    have := hrow (Sum.inr m); rwa [Fintype.sum_sum_type] at this
  have hpos : ∀ x ∈ st.activeSet, 0 < ‖st.siteA x‖ ∧ 0 < (st.site x).rExact.im := fun x hx =>
    ⟨(inv_pos.2 hC).trans_le (h.A_lo x hx), (inv_pos.2 hC).trans_le (h.r_im x hx)⟩
  refine ⟨by simpa using cSt_le (k := k) h.one (show 0 ≤ 4 by norm_num), fun x => ?_, fun x => ?_, fun x hx => ite_eq_right hx,
    fun x y => ?_, fun x => ?_, hcol, fun m' => ?_, fun x hx => ?_, fun x => ?_, fun x => ?_, fun x => ?_, hV, hw0, hw1⟩
  · change 0 ≤ (if x ∈ st.activeSet then ‖st.siteA x‖ else 0)
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  · have h1 := cSt_le (k := k) h.one (show 1 ≤ 4 by norm_num)
    rw [pow_one] at h1
    change (if x ∈ st.activeSet then ‖st.siteA x‖ else 0) ≤ _
    split_ifs with hx
    · exact (h.A_hi x hx).trans h1
    · linarith
  · unfold obsN; rw [hp.symm x y]
  · have := hrow (Sum.inl x); rwa [Fintype.sum_sum_type] at this
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => by rw [hsymC])) ((le_add_of_nonneg_left
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans (hcol m'))
  · obtain ⟨h1, h2⟩ := hpos x hx
    unfold wP; rw [ite_eq_left hx, le_div_iff₀ h1]
    have h3 := cSt_le (k := k) h.one (show 2 ≤ 4 by norm_num)
    calc (cSt k C)⁻¹ * ‖st.siteA x‖ ≤ (C ^ 2)⁻¹ * C := mul_le_mul (inv_anti₀ (by positivity) h3) (h.A_hi x hx)
          (norm_nonneg _) (by positivity)
      _ = C⁻¹ := by field_simp
      _ ≤ _ := h.r_im x hx
  · unfold wP
    split_ifs with hx
    · obtain ⟨h1, h2⟩ := hpos x hx
      rw [div_le_iff₀ h1]
      have h3 := cSt_le (k := k) h.one (show 2 ≤ 4 by norm_num)
      calc _ ≤ C := (Complex.im_le_norm _).trans (h.r_norm x hx)
        _ = C ^ 2 * C⁻¹ := by field_simp
        _ ≤ _ := mul_le_mul h3 (h.A_lo x hx) (by positivity) ((by positivity : (0 : ℝ) ≤ C ^ 2).trans h3)
    · exact (by positivity : (0 : ℝ) ≤ C ^ 2).trans (cSt_le (k := k) h.one (show 2 ≤ 4 by norm_num))
  · unfold wP
    split_ifs with hx
    · exact div_nonneg (hpos x hx).2.le (norm_nonneg _)
    · exact le_rfl
  · by_cases hx : x ∈ st.activeSet
    · obtain ⟨h1, h2⟩ := hpos x hx
      have e : ∑ y, ‖Kk (recOf st).a (obsN κ (recOf st) st.t) x y‖ * wP st y = ‖st.siteA x‖ * (st.fullRes x x).im := by
        rw [h.ward x, Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.subset_univ st.activeSet) fun y _ hy => by
          unfold wP; rw [ite_eq_right hy, mul_zero]]
        refine Finset.sum_congr rfl fun y hy => ?_
        obtain ⟨h3, -⟩ := hpos y hy
        unfold Kk obsN wP
        rw [ite_eq_left hy, recOf_a st hx, recOf_a st hy, recOf_g st hx hy]
        simp only [norm_mul, iso, Complex.norm_real, norm_norm, Real.norm_of_nonneg ht.le]
        field_simp
      rw [e]
      unfold wP
      rw [ite_eq_left hx, mul_div_assoc', le_div_iff₀ h1]
      calc _ = ‖st.siteA x‖ ^ 2 * (st.fullRes x x).im := by ring
        _ ≤ _ := h.im_diag hx
    · have e : ∀ y, Kk (recOf st).a (obsN κ (recOf st) st.t) x y = 0 := fun y => by
        unfold Kk; rw [show (recOf st).a x = 0 from ite_eq_right hx]; simp
      simp only [e, norm_zero, zero_mul, Finset.sum_const_zero]
      unfold wP; rw [ite_eq_right hx, mul_zero]

/-- The unperturbed equation is solvable. -/
lemma StartData.det {Ω μ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype μ] [DecidableEq μ] {a : Ω → ℝ}
    {N : Matrix Ω Ω ℂ} {Nb : Matrix Ω μ ℂ} {C : Matrix μ μ ℂ} {A : Finset Ω} {V : Ω → ℂ} {w : ℝ} {p : Ω → ℝ} {C₀ : ℝ}
    (h : StartData a N Nb C A V w p C₀) : IsUnit (1 - (w : ℂ) • (Kk a N * Matrix.diagonal V)).det := by
  have hN : OpNormLe (-((w : ℂ) • (Kk a N * Matrix.diagonal V))) (w * (2 * 1)) := by
    have h1 := Traces.opNormLe_neg (Traces.opNormLe_smul (w : ℂ) (Traces.opNormLe_mul h.K_op
      (Traces.opNormLe_diagonal V zero_le_one h.V_le)))
    rwa [Complex.norm_real, Real.norm_of_nonneg h.w0] at h1
  obtain ⟨Q, hQ1, -, -⟩ := HeatScores.exists_inv_one_add_of_opNormLe hN (by linarith [h.w1])
  rw [← sub_eq_add_neg] at hQ1
  exact Matrix.isUnit_det_of_right_inverse hQ1

/-- The constant of the crude estimate. -/
def crudeK (k : ℕ) (C : ℝ) : ℝ := 2 * cSt k C * C ^ 2 + 3 * cSt k C ^ 7

/-- The constant of the crude estimate, normalized. -/
def crudeC (k : ℕ) (C : ℝ) : ℝ := Real.sqrt (k + 1) * crudeK k C

lemma one_le_crudeC {C : ℝ} (hC : 1 ≤ C) (k : ℕ) : 1 ≤ crudeC k C := by
  have h1 : 1 ≤ cSt k C := by simpa using cSt_le (k := k) hC (show 0 ≤ 4 by norm_num)
  have h2 : 1 ≤ cSt k C ^ 7 := one_le_pow₀ h1
  have h3 : 0 ≤ 2 * cSt k C * C ^ 2 := by positivity
  have h4 : 1 ≤ Real.sqrt (k + 1) := Real.one_le_sqrt.2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h5 : 1 ≤ crudeK k C := by unfold crudeK; linarith
  exact one_le_mul_of_one_le_of_one_le h4 h5

/-- The image of a test after the stage is bounded. -/
lemma endV_sup {C q t : ℝ} {st' : GlobalStageState L} (h' : BdryL C st') (hq : 3 / 4 ≤ q) (ht : 0 < t)
    (hst : st'.t = q * t) {κ : ℂ →+* ℂ} (iso : ∀ z, ‖κ z‖ = ‖z‖) (sh : Fin k → Diffu.Shape)
    {φ : Torus3D L ⊕ Mix L k → ℂ} (hφ : ∀ i, ‖φ i‖ ≤ 1) (i : Torus3D L ⊕ Mix L k) :
    ‖endV (recOf st').a (obsK κ (recOf st') sh t) (liveO (recOf st') sh) φ i‖ ≤ 2 * cSt k C * C ^ 2 := by
  have hC := h'.pos
  have hC1 := h'.one
  have hw : ∀ j : Torus3D L ⊕ Mix L k, ‖(wgt (recOf st').a j : ℂ)‖ ≤ C := fun j => by
    rcases j with x | m
    · change ‖((if x ∈ st'.activeSet then ‖st'.siteA x‖ else 0 : ℝ) : ℂ)‖ ≤ C
      rw [Complex.norm_real]
      split_ifs with hx
      · rw [norm_norm]; exact h'.A_hi x hx
      · rw [norm_zero]; exact hC.le
    · change ‖((1 : ℝ) : ℂ)‖ ≤ C
      rw [Complex.norm_real, norm_one]; exact hC1
  have hS0 : 0 ≤ cSt k C := by unfold cSt; positivity
  have hrow : ∑ j, ‖obsK κ (recOf st') sh t i j‖ ≤ 2 * cSt k C := by
    refine (obsK_row sh (padded_recOf h'.hL st') iso ht.le (β := 4 * C ^ 4) (by positivity) (fun x hx => ?_) i).trans
      (le_of_eq (by unfold cSt; ring))
    have h1 := h'.row hx
    rw [hst] at h1
    have e : ∑ y ∈ (recOf st').D, ‖(recOf st').g x y‖ ^ 2 = ∑ y ∈ st'.activeSet, ‖st'.fullRes x y‖ ^ 2 :=
      Finset.sum_congr rfl fun y hy => by rw [recOf_g st' hx hy]
    rw [e]
    set s := ∑ y ∈ st'.activeSet, ‖st'.fullRes x y‖ ^ 2
    have h2 : 0 ≤ t * s := mul_nonneg ht.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h3 : 3 / 4 * (t * s) ≤ q * (t * s) := mul_le_mul_of_nonneg_right hq h2
    have h4 : 0 ≤ C ^ 4 := by positivity
    nlinarith
  unfold endV
  split_ifs with hi
  · rw [norm_mul]
    have h2 : ‖∑ j ∈ liveO (recOf st') sh, obsK κ (recOf st') sh t i j * (wgt (recOf st').a j * φ j)‖ ≤ 2 * cSt k C * C := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun j => ‖obsK κ (recOf st') sh t i j‖ * C) fun j _ => ?_).trans ?_)
      · rw [norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact (mul_le_mul (hw j) (hφ j) (norm_nonneg _) hC.le).trans_eq (mul_one _)
      · rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ hC.le
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _).trans hrow
    calc _ ≤ C * (2 * cSt k C * C) := mul_le_mul (hw i) h2 (norm_nonneg _) hC.le
      _ = _ := by ring
  · rw [norm_zero]; positivity

/-- **The crude bound of the errors of one stage**, for two states without any relation except the clock. -/
theorem stageErrV_crude {C q t : ℝ} {st st' : GlobalStageState L} (h : BdryL C st) (h' : BdryL C st') (hq : 3 / 4 ≤ q)
    (hq1 : q ≤ 1) (hst : st.t = t) (hst' : st'.t = q * t) (sh : Fin k → Diffu.Shape) :
    StageErrV q t (recOf st) (recOf st') sh (fun _ => 0) (crudeC k C) := by
  have ht : 0 < t := hst ▸ h.t0
  have hq0 : 0 ≤ q := by linarith
  have hw0 : 0 ≤ 1 - q := by linarith
  have hw1 : 1 - q ≤ 1 / 4 := by linarith
  have hY : 0 ≤ crudeC k C := zero_le_one.trans (one_le_crudeC h.one k)
  have key : ∀ (κ : ℂ →+* ℂ), (∀ z, ‖κ z‖ = ‖z‖) → ∀ V : Torus3D L → ℂ, (∀ x, ‖V x‖ ≤ 1) →
      IsUnit (1 - ((1 - q : ℝ) : ℂ) • (Kk (recOf st).a (obsN κ (recOf st) t) * Matrix.diagonal V)).det ∧
      ∀ φ : Torus3D L ⊕ Mix L k → ℂ, (∀ i, ‖φ i‖ ≤ 1) →
        vecNorm (dlt κ (recOf st) (recOf st') sh t V (1 - q) φ) ≤ crudeC k C * Real.sqrt ((L : ℝ) ^ 3) := by
    intro κ iso V hV
    have hS := h.start iso sh hV hw0 hw1
    rw [hst] at hS
    refine ⟨hS.det, fun φ hφ => ?_⟩
    have hcard : (Fintype.card (Torus3D L ⊕ Mix L k) : ℝ) = (k + 1) * (L : ℝ) ^ 3 := by
      simp [Torus3D, ZMod.card]; ring
    have h1 : ∀ i, ‖dlt κ (recOf st) (recOf st') sh t V (1 - q) φ i‖ ≤ crudeK k C := fun i => by
      unfold dlt crudeK
      rw [Pi.sub_apply]
      exact (norm_sub_le _ _).trans (add_le_add (endV_sup h' hq ht hst' iso sh hφ i) (hS.mainV_sup hφ i))
    have hK : 0 ≤ crudeK k C := (norm_nonneg _).trans (h1 (Sum.inl 0))
    refine (vecNorm_card Finset.univ _ hK (fun i _ => h1 i) fun i hi => absurd (Finset.mem_univ i) hi).trans (le_of_eq ?_)
    rw [Finset.card_univ, hcard, Real.sqrt_mul (by positivity)]
    unfold crudeC; ring
  obtain ⟨d1, e1⟩ := key (starRingEnd ℂ) (fun z => Complex.norm_conj z) (fun _ => 1) fun _ => by rw [norm_one]
  obtain ⟨d2, e2⟩ := key (RingHom.id ℂ) (fun _ => rfl) (fun _ => 0) fun _ => by rw [norm_zero]; exact zero_le_one
  exact stageErrV_of_ends (padded_recOf h.hL st) (padded_recOf h.hL st') hq0 hq1 hY d1 d2 e1 e2

end State

section Run

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {c : Consts4 ha hab hb}

/-- Commit and second reset keep the clock. -/
lemma halfView_t {k : Consts3 ha hab hb} {z : Hz k} {ω : z.Om} {n : ℕ} {mid N : GlobalStageState z.H.L}
    (h : HalfView z ω n mid N) {τ : ℝ} (ht : mid.t = τ) : N.t = τ := by
  cases h with
  | noclear => exact ht
  | clear V F hcl R hTT zz rs hz => exact ht

/-- **The errors of every stage of the finished run are bounded** by one constant, which depends on `c` and on the
number of shapes only. No lower bound of the clock and no smallness of the slots is used. -/
theorem run_crude (V : ViolRows c) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (sh : Fin k → Diffu.Shape) (z : Hz c.k) {N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ}
      {n₀ : ReplayNode z.H.L z.P.Nc z.H.m → ℕ} (G₀ : DagRow z (stdT c.k c.D z) N n₀)
      (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS) (n : ℕ) (hn : n + 1 ≤ z.H.m),
      ∀ E ∈ Ioo z.P.u z.P.v, E ∉ excE V z G₀ G → ∀ ω : z.Om,
      StageErrV z.P.q (z.H.clock n) (recOf ((runOf (V.rows z) G ω n (Nat.le_of_succ_le hn)).state E))
        (recOf ((runOf (V.rows z) G ω (n + 1) hn).state E)) sh (fun _ => 0) C := by
  set P₀ := refP c.k with hP₀
  set C := max 1 (max (max P₀.c_r⁻¹ P₀.C_r) (max P₀.c_A⁻¹ P₀.C_A)) with hC
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC0 : 0 < C := by linarith
  have m4 : P₀.c_r⁻¹ ≤ C := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have m5 : P₀.C_r ≤ C := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have m6 : P₀.c_A⁻¹ ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have m7 : P₀.C_A ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨crudeC k C, one_le_crudeC hC1 k, ?_⟩
  intro sh z N n₀ G₀ G n hn E hE hoff ω
  have hc := excE_cuts V z G₀ G hoff ω (n + 1) hn
  have W := run_stageView (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join (c.second z) G ω
    n hn hE hc
  obtain ⟨hleg, hst⟩ := W.in_legal hE
  obtain ⟨-, hmt⟩ := W.mid_legal (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join hE
  have hNt := halfView_t W.half hmt
  have hlam : z.P.C_r * z.H.lam ≤ 1 := by
    have h1 := z.facts.small.sweep.small
    have h2 : 0 ≤ z.H.lam := Real.sqrt_nonneg _
    nlinarith
  have hL : ∀ {st : GlobalStageState z.H.L}, LegalStageBoundary z.P z.H (fullOmegaTrueSign ω) st → BdryL C st :=
    fun h => bdryL_of_legal h hC1 ((inv_le_comm₀ hC0 P₀.hcr_pos).2 m4) m5 ((inv_le_comm₀ hC0 P₀.hcA_pos).2 m6) m7 hlam
  exact stageErrV_crude (hL hleg) (hL W.legal) z.P.hq_lo.le z.P.hq_lt1.le hst (hNt.trans (z.H.clock_succ n)) sh

/-- **The stages whose clock is not small.** The hypotheses on the slots, the stage and the clock are not used:
`run_crude` holds without them. -/
theorem run_large (V : ViolRows c) (_hsm : SmallSlots c) {t₀ : ℝ} (_h0 : 0 < t₀) {k : ℕ} (sh : Fin k → Diffu.Shape) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : Hz c.k) {N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ}
      {n₀ : ReplayNode z.H.L z.P.Nc z.H.m → ℕ} (G₀ : DagRow z (stdT c.k c.D z) N n₀)
      (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS) (n : ℕ) (hn : n + 1 ≤ z.H.m), 1 ≤ n →
      z.H.clock n ^ Freedman.aPar < z.H.lam → t₀ ≤ z.H.clock n → ∀ E ∈ Ioo z.P.u z.P.v, E ∉ excE V z G₀ G → ∀ ω : z.Om,
      StageErrV z.P.q (z.H.clock n) (recOf ((runOf (V.rows z) G ω n (Nat.le_of_succ_le hn)).state E))
        (recOf ((runOf (V.rows z) G ω (n + 1) hn).state E)) sh (fun _ => 0) C := by
  obtain ⟨C, hC, h⟩ := run_crude V k
  exact ⟨C, hC, fun z _ _ G₀ G n hn _ _ _ E hE hoff ω => h sh z G₀ G n hn E hE hoff ω⟩

end Run

end

end Anderson3D.AugSweep
