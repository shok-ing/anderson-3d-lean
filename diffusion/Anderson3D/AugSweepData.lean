import Anderson3D.AugSweepNode
import Anderson3D.GapALegalFormMid

/-!
# The augmented sweep, part 22: the hypotheses of the deterministic estimate, from the states of the run

* `BdryOK C st`: what is used of the entering state: inverse, exact reset, bounds of `r` and `A`. `bdryOK_of_legal`: every
  legal stage boundary has it, with a constant from the scale parameters.
* `BdryOK.start`: `StartData`, with the weight `p = Im r / |A|`. The diagonal of `F` is not removed, so `F p ≤ (1 + t C²) p`.
* `liveData_rec`: `LiveData`.
* `endData_of_close`: `EndData` from (R9).
* `lost_card`: the number of lost indices, from (R8).
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Anderson3D Anderson3D.Operator Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapALegal
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

set_option linter.unusedSectionVars false

variable {L : ℕ} [NeZero L] {k : ℕ}

lemma rateExp_pos : 0 < rateExp := by unfold rateExp Freedman.aStarPar Freedman.sPar; norm_num

/-- The entering state of a sweep. -/
structure BdryOK (C : ℝ) (st : GlobalStageState L) : Prop where
  one : 1 ≤ C
  hL : 3 ≤ L
  t0 : 0 < st.t
  t1 : st.t * C ^ 2 ≤ 1
  inv : IsUnit st.fullOp.det
  reset : ∀ i ∈ st.activeSet, st.siteU i = 0
  r_im : ∀ i ∈ st.activeSet, C⁻¹ ≤ (st.site i).rExact.im
  r_norm : ∀ i ∈ st.activeSet, ‖(st.site i).rExact‖ ≤ C
  A_lo : ∀ i ∈ st.activeSet, C⁻¹ ≤ ‖st.siteA i‖
  A_hi : ∀ i ∈ st.activeSet, ‖st.siteA i‖ ≤ C

theorem bdryOK_of_legal {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}
    (h : LegalStageBoundary P H η st) {C : ℝ} (hC : 1 ≤ C) (h1 : C⁻¹ ≤ P.c_r) (h2 : P.C_r ≤ C) (h3 : C⁻¹ ≤ P.c_A)
    (h4 : P.C_A ≤ C) (ht : st.t * C ^ 2 ≤ 1) : BdryOK C st where
  one := hC
  hL := by have := H.hL_ge8; omega
  t0 := by rw [h.t_eq]; exact H.clock_pos _
  t1 := ht
  inv := Matrix.isUnit_det_of_right_inverse h.inv_right
  reset := h.exact_reset
  r_im i hi := h1.trans (h.r_bounds i hi).1
  r_norm i hi := (h.r_bounds i hi).2.2.trans h2
  A_lo i hi := h3.trans (h.A_bounds i hi).1
  A_hi i hi := (h.A_bounds i hi).2.1.trans h4

namespace BdryOK

variable {C : ℝ} {st : GlobalStageState L} (h : BdryOK C st)

include h

lemma pos : 0 < C := by linarith [h.one]

/-- At the exact reset `|A|² Im G_xx ≤ 2 Im r`. -/
theorem im_diag {x : Torus3D L} (hx : x ∈ st.activeSet) :
    ‖st.siteA x‖ ^ 2 * (st.fullRes x x).im ≤ 2 * (st.site x).rExact.im := by
  have hC := h.pos
  have hA0 : st.siteA x ≠ 0 := fun h0 => by
    have := h.A_lo x hx; rw [h0, norm_zero] at this; exact absurd this (not_le.2 (inv_pos.2 hC))
  have hr0 : 0 < (st.site x).rExact.im := (inv_pos.2 hC).trans_le (h.r_im x hx)
  have hrn := h.r_norm x hx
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
    have := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hrn 2) h.t0.le).trans h.t1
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

end BdryOK

/-- The weight `Im r / |A|`. -/
def wP (st : GlobalStageState L) (x : Torus3D L) : ℝ :=
  if x ∈ st.activeSet then (st.site x).rExact.im / ‖st.siteA x‖ else 0

/-- The constant of the start data. -/
def cSt (k : ℕ) (C : ℝ) : ℝ := 32 * (k + 1) * C ^ 4

lemma cSt_le {C : ℝ} (hC : 1 ≤ C) {j : ℕ} (hj : j ≤ 4) : C ^ j ≤ cSt k C := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold cSt
  refine (pow_le_pow_right₀ hC hj).trans (le_mul_of_one_le_left (by positivity) ?_)
  linarith

lemma recOf_g (st : GlobalStageState L) {x y : Torus3D L} (hx : x ∈ st.activeSet) (hy : y ∈ st.activeSet) :
    (recOf st).g x y = st.fullRes x y := ite_eq_left ⟨hx, hy⟩

lemma recOf_a (st : GlobalStageState L) {x : Torus3D L} (hx : x ∈ st.activeSet) : (recOf st).a x = ‖st.siteA x‖ :=
  ite_eq_left hx

/-- **`StartData` from the entering state.** -/
theorem BdryOK.start {C : ℝ} {st : GlobalStageState L} (h : BdryOK C st) {κ : ℂ →+* ℂ} (iso : ∀ z, ‖κ z‖ = ‖z‖)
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

/-- **`LiveData`.** -/
theorem liveData_rec {κ : ℂ →+* ℂ} (r : Diffu.StageRec L) (sh : Fin k → Diffu.Shape) (t : ℝ) :
    LiveData (obsN κ r t) (obsB κ r sh t) (obsC κ r sh t) r.D (liveO r sh) :=
  ⟨fun _ => mem_liveO_inl, fun x _ hm => obsB_dead x hm, fun _ _ h => obsC_dead h⟩

lemma liveO_mono {r r' : Diffu.StageRec L} (sh : Fin k → Diffu.Shape) (h : r'.D ⊆ r.D) : liveO r' sh ⊆ liveO r sh := by
  intro i hi
  rcases i with x | m
  · exact mem_liveO_inl.2 (h (mem_liveO_inl.1 hi))
  · obtain ⟨h1, h2⟩ := mem_liveO_inr.1 hi
    exact mem_liveO_inr.2 ⟨h h1, h h2⟩

/-- **The number of lost indices.** -/
theorem lost_card {r r' : Diffu.StageRec L} (sh : Fin k → Diffu.Shape) :
    (liveO r sh \ liveO r' sh).card ≤ (2 * k + 1) * (r.D \ r'.D).card := by
  classical
  set Z := r.D \ r'.D with hZ
  have hsub : liveO r sh \ liveO r' sh ⊆ Z.image (Sum.inl : Torus3D L → Torus3D L ⊕ Mix L k) ∪
      ((Z ×ˢ (Finset.univ : Finset (Fin k))).image (fun p => (Sum.inr (p.1, p.2) : Torus3D L ⊕ Mix L k)) ∪
        (Z ×ˢ (Finset.univ : Finset (Fin k))).image
          fun p => (Sum.inr (p.1 - projTorus L (sh p.2).1, p.2) : Torus3D L ⊕ Mix L k)) := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
    rcases i with x | m
    · refine Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨mem_liveO_inl.1 h1, fun h => h2 ?_⟩))
      exact mem_liveO_inl.2 h
    · obtain ⟨h3, h4⟩ := mem_liveO_inr.1 h1
      refine Finset.mem_union_right _ ?_
      by_cases h5 : m.1 ∈ r'.D
      · have h6 : m.1 + projTorus L (sh m.2).1 ∉ r'.D := fun h => h2 (mem_liveO_inr.2 ⟨h5, h⟩)
        refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(m.1 + projTorus L (sh m.2).1, m.2), ?_, ?_⟩)
        · exact Finset.mem_product.2 ⟨Finset.mem_sdiff.2 ⟨h4, h6⟩, Finset.mem_univ _⟩
        · simp
      · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨m, ?_, rfl⟩)
        exact Finset.mem_product.2 ⟨Finset.mem_sdiff.2 ⟨h3, h5⟩, Finset.mem_univ _⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le
    ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le))) |>.trans ?_)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  exact le_of_eq (by ring)

/-- **`EndData` from (R9).** -/
theorem endData_of_close {C : ℝ} {st se st' : GlobalStageState L} (h : BdryOK C st) (hc : ResetClose C st se st')
    (hsub : st'.activeSet ⊆ st.activeSet) (ht1 : st.t ≤ 1) {κ : ℂ →+* ℂ} (iso : ∀ z, ‖κ z‖ = ‖z‖)
    (sh : Fin k → Diffu.Shape) :
    EndData (recOf st).a (recOf st').a (obsK κ (recOf se) sh st.t) (obsK κ (recOf st') sh st.t) (liveO (recOf st') sh)
      (cSt k C) (32 * (k + 1) * C ^ 2 * st.t ^ rateExp) := by
  have hC := h.pos
  have hC1 := h.one
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ht := h.t0
  have hτ0 : 0 ≤ st.t ^ rateExp := Real.rpow_nonneg ht.le _
  have hτ1 : st.t ^ rateExp ≤ 1 := Real.rpow_le_one ht.le ht1 rateExp_pos.le
  have hp' := padded_recOf h.hL st'
  have hpe := padded_recOf h.hL se
  have hC2 : C ≤ C ^ 2 := by nlinarith
  have hwc : ∀ i ∈ liveO (recOf st') sh, |wgt (recOf st').a i - wgt (recOf st).a i| ≤ 2 * C * st.t ^ rateExp := fun i hi => by
    rcases i with x | m
    · have hx : x ∈ st'.activeSet := mem_liveO_inl.1 hi
      change |(recOf st').a x - (recOf st).a x| ≤ _
      rw [recOf_a st' hx, recOf_a st (hsub hx)]
      have h1 := hc.A_sweep x hx
      have h2 := hc.A_reset x hx
      have h3 := abs_add_le (‖st'.siteA x‖ - ‖se.siteA x‖) (‖se.siteA x‖ - ‖st.siteA x‖)
      rw [sub_add_sub_cancel] at h3
      linarith
    · change |(1 : ℝ) - 1| ≤ _
      rw [sub_self, abs_zero]; positivity
  have hle : 2 * C * st.t ^ rateExp ≤ 32 * (k + 1) * C ^ 2 * st.t ^ rateExp := by
    refine mul_le_mul_of_nonneg_right ?_ hτ0
    nlinarith [mul_nonneg hk (sq_nonneg C)]
  refine ⟨by positivity, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => (hwc i hi).trans hle⟩
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _).trans
      ((obsK_row sh hp' iso ht.le (β := C ^ 2) (sq_nonneg C) (fun x hx => ?_) i).trans ?_)
    · refine le_trans (le_of_eq ?_) (hc.row_st' x hx)
      refine congrArg _ (Finset.sum_congr rfl fun y hy => ?_)
      rw [recOf_g st' hx hy]
    · unfold cSt
      have : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ hC1 (by norm_num)
      nlinarith [mul_nonneg hk (sq_nonneg C), mul_nonneg hk (sq_nonneg (C ^ 2)), mul_le_mul_of_nonneg_left this hk]
  · set g := cutG st'.activeSet (recOf se).g with hg
    have hgv : ∀ x ∈ st'.activeSet, ∀ y ∈ st'.activeSet, g x y = se.fullRes x y := fun x hx y hy => by
      rw [hg]; unfold cutG; rw [ite_eq_left ⟨hx, hy⟩, recOf_g se (hc.sub hx) (hc.sub hy)]
    have hg0 : ∀ x y, x ∉ st'.activeSet ∨ y ∉ st'.activeSet → g x y = 0 := fun x y hxy => ite_eq_right fun h' => by
      rcases hxy with h1 | h1
      · exact h1 h'.1
      · exact h1 h'.2
    -- a row sum over all sites is one over the surviving sites
    have full : ∀ (f : Matrix (Torus3D L) (Torus3D L) ℂ) (f' : Matrix (Torus3D L) (Torus3D L) ℂ) (c : ℝ), 0 ≤ c →
        (∀ x y, x ∉ st'.activeSet ∨ y ∉ st'.activeSet → f x y = 0) →
        (∀ x ∈ st'.activeSet, ∀ y ∈ st'.activeSet, f x y = f' x y) →
        (∀ x ∈ st'.activeSet, st.t * ∑ y ∈ st'.activeSet, ‖f' x y‖ ^ 2 ≤ c) → ∀ x, st.t * ∑ y, ‖f x y‖ ^ 2 ≤ c := by
      intro f f' c hc0 f0 ff fb x
      by_cases hx : x ∈ st'.activeSet
      · refine le_trans (le_of_eq ?_) (fb x hx)
        rw [← Finset.sum_subset (Finset.subset_univ st'.activeSet) fun y _ hy => by
          rw [f0 x y (Or.inr hy), norm_zero, zero_pow two_ne_zero]]
        exact congrArg _ (Finset.sum_congr rfl fun y hy => by rw [ff x hx y hy])
      · rw [Finset.sum_eq_zero fun y _ => by rw [f0 x y (Or.inl hx), norm_zero, zero_pow two_ne_zero], mul_zero]
        exact hc0
    have h1 := full g se.fullRes (C ^ 2) (sq_nonneg C) hg0 hgv hc.row_se
    have h2 := full (recOf st').g st'.fullRes (C ^ 2) (sq_nonneg C) hp'.g (fun x hx y hy => recOf_g st' hx hy) hc.row_st'
    have h3 := full (fun x y => (recOf st').g x y - g x y) (fun x y => st'.fullRes x y - se.fullRes x y)
      ((C * st.t ^ rateExp) ^ 2) (sq_nonneg _) (fun x y hxy => by rw [hp'.g x y hxy, hg0 x y hxy, sub_zero])
      (fun x hx y hy => by rw [recOf_g st' hx hy, hgv x hx y hy]) hc.row
    have h4 := hh_diff sh iso ht.le hC.le (mul_nonneg hC.le hτ0) h1 h2 h3 i
    refine le_trans ?_ (h4.trans (le_of_eq (by ring)))
    refine le_trans (Finset.sum_le_sum fun j hj => le_of_eq ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (liveO (recOf st') sh)) fun _ _ _ => norm_nonneg _)
    have hm := liveO_mono (r := recOf se) (r' := recOf st') sh hc.sub
    rw [obsK_eq sh hp', obsK_eq sh hpe, ite_eq_left ⟨hi, hj⟩, ite_eq_left ⟨hm hi, hm hj⟩]
    have e : hh sh g i j = hh sh (recOf se).g i j := hh_cut sh (r := recOf st') hi hj _
    rw [e]
  · have h1 : |wgt (recOf st).a i| ≤ C := by
      rcases i with x | m
      · change |(recOf st).a x| ≤ C
        have hx : x ∈ st'.activeSet := mem_liveO_inl.1 hi
        rw [recOf_a st (hsub hx), abs_norm]; exact h.A_hi x (hsub hx)
      · change |(1 : ℝ)| ≤ C; rw [abs_one]; exact hC1
    have h2 := hwc i hi
    have h3 : |wgt (recOf st').a i| ≤ |wgt (recOf st').a i - wgt (recOf st).a i| + |wgt (recOf st).a i| := by
      have := abs_add_le (wgt (recOf st').a i - wgt (recOf st).a i) (wgt (recOf st).a i)
      rwa [sub_add_cancel] at this
    have h4 : 2 * C * st.t ^ rateExp ≤ 2 * C := mul_le_of_le_one_right (by positivity) hτ1
    have h5 := pow_le_pow_right₀ hC1 (show 1 ≤ 4 by norm_num)
    rw [pow_one] at h5
    unfold cSt
    nlinarith [mul_nonneg hk (pow_nonneg hC.le 4)]

end

end Anderson3D.AugSweep
