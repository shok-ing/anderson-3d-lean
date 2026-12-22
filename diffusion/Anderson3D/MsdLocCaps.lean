import Anderson3D.MsdLocTrial
import Anderson3D.MsdTileCon

/-!
# The bounds of the locality at every prefix of a committed trial

Moment proof, steps 4 and 10. The contraction `tile_con` holds at the prestates of a trial. Here it is proved from `PreCaps`,
which holds at every prefix, the end included.

* `caps_ward`: the identity of Ward. `caps_im`: `Im G_ii ≤ (1 + ξ) v_i`.
* **`caps_con`**: the contraction. **`caps_locK`**: all bounds `LocK`.
-/

namespace Anderson3D.Msd

open Finset
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.AugSweep Anderson3D.GapALegal
open AndersonTools
open scoped BigOperators Matrix

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {st : TileExecState P H T} {C : ℝ}

/-- The identity of Ward. -/
lemma caps_ward (h : PreCaps T C st) (i : Torus3D H.L) :
    (st.fullG i i).im = ∑ x ∈ st.curSt.activeSet, (st.portMass x * T.t * (st.curSt.site x).rExact.im) * ‖st.fullG i x‖ ^ 2 := by
  let H₀ : Matrix (Torus3D H.L) (Torus3D H.L) ℂ :=
    -Operator.torusAdj3D H.L + Matrix.diagonal (fun x => ((st.curSt.site x).a : ℂ))
  let d : Torus3D H.L → ℂ := fun x =>
    if x ∈ st.curSt.activeSet then ((st.portMass x * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact else 0
  have hH₀_herm : H₀.IsHermitian := by
    refine (Operator.torusAdj3D_isHermitian H.L).neg.add ?_
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    ext x; simp
  have hop : tilePhysOp T st = H₀ - (st.curSt.E : ℂ) • 1 - Matrix.diagonal d := by
    ext u v
    simp only [tilePhysOp, H₀, d, tilePhysDiag, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv; simp only [ite_true]
      cases hk : (st.curSt.site u).kind <;>
        simp [GlobalStageState.activeSet, hk] <;> ring
    · simp [huv]
  have hHG' : (H₀ - (st.curSt.E : ℂ) • 1 - Matrix.diagonal d) * st.fullG = 1 := hop ▸ h.inv
  have hGH' : st.fullG * (H₀ - (st.curSt.E : ℂ) • 1 - Matrix.diagonal d) = 1 := by
    rw [← Matrix.inv_eq_right_inv hHG']
    exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hHG')
  have h1 := congrArg Complex.re (TrialUpdates.ward_complex_symm_entry_eq hH₀_herm st.curSt.E h.symm hHG' hGH' i i).2
  have hre : (∑ x : Torus3D H.L, ((d x).im : ℂ) * st.fullG i x * star (st.fullG i x)).re =
      ∑ x ∈ st.curSt.activeSet, (st.portMass x * T.t * (st.curSt.site x).rExact.im) * ‖st.fullG i x‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ st.curSt.activeSet) (fun x _ hx => by simp [d, hx]), Complex.re_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [d, hx, ↓reduceIte, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rwa [Complex.ofReal_re, hre] at h1

/-- The error of the diagonal. -/
def xiC (C t : ℝ) : ℝ := t * C ^ 2 + C * t ^ Freedman.aStarPar * (C * C)

/-- **The diagonal of the Green function.** -/
lemma caps_im (hC : 1 ≤ C) (h : PreCaps T C st) {i : Torus3D H.L} (hi : i ∈ st.curSt.activeSet) :
    (st.fullG i i).im ≤ (1 + xiC C T.t) * vT T st i := by
  have ht := T.t_pos
  have hC0 : 0 < C := by linarith
  have hU := h.lag i hi
  have r1 := h.r_im i hi
  have r2 := h.r_norm i hi
  have a1 := h.A_lo i hi
  have a2 := h.A_hi i hi
  obtain ⟨m1, m2⟩ := h.mass i hi
  have hm0 : 0 ≤ st.portMass i := P.hq0.le.trans m1
  have hA0 : 0 < ‖tileSiteA T st i‖ := (inv_pos.2 hC0).trans_le a1
  have hAne : tileSiteA T st i ≠ 0 := norm_pos_iff.1 hA0
  have hr0 : 0 < (st.curSt.site i).rExact.im := (inv_pos.2 hC0).trans_le r1
  have hv : vT T st i = (st.curSt.site i).rExact.im / ‖tileSiteA T st i‖ ^ 2 := by unfold vT; exact ite_eq_left hi
  have hv0 : 0 < vT T st i := by rw [hv]; positivity
  have hCr2 : ‖(st.curSt.site i).rExact‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) r2 2
  -- `G = U / A + ρ / A`
  have h1 : ∃ ρ : ℂ, st.fullG i i = tileDiagU T st i / tileSiteA T st i + ρ / tileSiteA T st i ∧
      (ρ / tileSiteA T st i).im ≤ (1 + T.t * C ^ 2) * vT T st i := by
    by_cases hk : (st.curSt.site i).kind = .coupled
    · have e1 : tileSiteA T st i = Replay.A_coupled (st.curSt.site i).a (st.portMass i * T.t) (st.curSt.site i).rExact := by
        unfold tileSiteA; exact ite_eq_left hk
      have e2 : tileDiagU T st i = Replay.U_coupled (st.curSt.site i).a (st.portMass i * T.t) (st.curSt.site i).rExact (st.fullG i i) := by
        unfold tileDiagU; exact ite_eq_left hk
      refine ⟨(st.curSt.site i).rExact, ?_, ?_⟩
      · rw [e2]; unfold Replay.U_coupled; rw [← e1]; field_simp; ring
      · have h2 : ((st.curSt.site i).rExact / tileSiteA T st i).im =
            (1 + st.portMass i * T.t * ‖(st.curSt.site i).rExact‖ ^ 2) * (st.curSt.site i).rExact.im / ‖tileSiteA T st i‖ ^ 2 := by
          rw [e1]; exact Replay.im_div_A_coupled _ _ _
        rw [h2, hv, mul_div_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := mul_le_mul (mul_le_of_le_one_left ht.le m2) hCr2 (sq_nonneg _) ht.le
        linarith
    · have e1 : tileSiteA T st i = ((st.curSt.site i).ℓ : ℂ) := by unfold tileSiteA; exact ite_eq_right hk
      have e2 : tileDiagU T st i = Replay.U_aux (st.curSt.site i).ℓ (st.curSt.site i).rExact (st.fullG i i) := by
        unfold tileDiagU; exact ite_eq_right hk
      refine ⟨(st.curSt.site i).rExact / tileSiteA T st i, ?_, ?_⟩
      · rw [e2]; unfold Replay.U_aux; rw [← e1]; field_simp; ring
      · have h2 : ((st.curSt.site i).rExact / tileSiteA T st i / tileSiteA T st i).im = vT T st i := by
          rw [hv, e1, div_div, ← Complex.ofReal_mul, Complex.div_ofReal_im, Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_two]
        rw [h2]
        refine le_mul_of_one_le_left hv0.le ?_
        have : 0 ≤ T.t * C ^ 2 := by positivity
        linarith
  obtain ⟨ρ, e, hρ⟩ := h1
  have h3 : (tileDiagU T st i / tileSiteA T st i).im ≤ C * T.t ^ Freedman.aStarPar * (C * C) * vT T st i := by
    refine ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans ?_
    rw [norm_div, hv, div_le_iff₀ hA0]
    have h4 : 1 ≤ C * C * ((st.curSt.site i).rExact.im / ‖tileSiteA T st i‖ ^ 2) * ‖tileSiteA T st i‖ := by
      have h5 : C * C * ((st.curSt.site i).rExact.im / ‖tileSiteA T st i‖ ^ 2) * ‖tileSiteA T st i‖ =
          C * (C * (st.curSt.site i).rExact.im) / ‖tileSiteA T st i‖ := by field_simp
      rw [h5, one_le_div hA0]
      have h6 : 1 ≤ C * (st.curSt.site i).rExact.im := by
        have := mul_le_mul_of_nonneg_left r1 hC0.le
        rwa [mul_inv_cancel₀ hC0.ne'] at this
      nlinarith
    have hτ : 0 ≤ C * T.t ^ Freedman.aStarPar := mul_nonneg hC0.le (Real.rpow_nonneg ht.le _)
    calc _ ≤ C * T.t ^ Freedman.aStarPar * 1 := by rw [mul_one]; exact hU
      _ ≤ C * T.t ^ Freedman.aStarPar * (C * C * ((st.curSt.site i).rExact.im / ‖tileSiteA T st i‖ ^ 2) * ‖tileSiteA T st i‖) :=
          mul_le_mul_of_nonneg_left h4 hτ
      _ = _ := by ring
  rw [e, Complex.add_im]
  unfold xiC
  linarith

lemma xiC_nn (hC : 1 ≤ C) {t : ℝ} (ht : 0 < t) : 0 ≤ xiC C t := by
  have : 0 ≤ C := by linarith
  unfold xiC; positivity

/-- The bounds of `v`. -/
lemma caps_v (hC : 1 ≤ C) (h : PreCaps T C st) (i : Torus3D H.L) : (C ^ 3)⁻¹ ≤ vT T st i ∧ vT T st i ≤ C ^ 3 := by
  have hC0 : 0 < C := by linarith
  have h3 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  unfold vT
  split_ifs with hi
  · have r1 := h.r_im i hi
    have r2 := ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (h.r_norm i hi)
    have a1 := h.A_lo i hi
    have a2 := h.A_hi i hi
    have hA0 : 0 < ‖tileSiteA T st i‖ := (inv_pos.2 hC0).trans_le a1
    constructor
    · rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ r1
      calc (C ^ 3)⁻¹ * ‖tileSiteA T st i‖ ^ 2 ≤ (C ^ 3)⁻¹ * C ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA0.le a2 2) (by positivity)
        _ = C⁻¹ := by field_simp
    · rw [div_le_iff₀ (by positivity)]
      refine r2.trans ?_
      calc C = C ^ 3 * C⁻¹ ^ 2 := by field_simp
        _ ≤ C ^ 3 * ‖tileSiteA T st i‖ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a1 2) (by positivity)
  · exact ⟨inv_le_one_of_one_le₀ h3, h3⟩

/-- The diagonal is not negative, and bounded. -/
lemma caps_b {av : Torus3D H.L → ℝ} {β ζ : ℝ} (h : PreCaps T C st) (hβ0 : 0 ≤ β) (hβ : β ≤ P.q) (hζ : 0 ≤ ζ)
    (hav : AvOk T av ζ st) (i : Torus3D H.L) : 0 ≤ bT T av β st i ∧ bT T av β st i ≤ ((1 + ζ) * C) ^ 2 := by
  unfold bT
  split_ifs with hi
  · obtain ⟨m1, m2⟩ := h.mass i hi
    obtain ⟨a1, a2⟩ := hav i hi
    have a3 := h.A_hi i hi
    have a4 := norm_nonneg (tileSiteA T st i)
    have h1 : av i ^ 2 ≤ ((1 + ζ) * C) ^ 2 := pow_le_pow_left₀ (a4.trans a1) (a2.trans (mul_le_mul_of_nonneg_left a3 (by linarith))) 2
    refine ⟨mul_nonneg (sq_nonneg _) (by linarith), ?_⟩
    exact (mul_le_of_le_one_right (sq_nonneg _) (by linarith)).trans h1
  · exact ⟨le_rfl, sq_nonneg _⟩

/-- **The contraction.** -/
theorem caps_con (hC : 1 ≤ C) (h : PreCaps T C st) {av : Torus3D H.L → ℝ} {β ζ η : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ P.q) (hζ : 0 ≤ ζ)
    (hav : AvOk T av ζ st) (hη : 0 < η) (hnum : (1 + ζ) ^ 2 * (1 - β) * (1 + xiC C T.t) ≤ 1 - η) :
    Con (kerE T st * Matrix.diagonal (bT T av β st)) (vT T st) η := by
  have ht := T.t_pos
  have hC0 : 0 < C := by linarith
  have hv0 : ∀ i, 0 < vT T st i := fun i => (by positivity : (0 : ℝ) < (C ^ 3)⁻¹).trans_le (caps_v hC h i).1
  have hb0 := fun i => (caps_b h hβ0 hβ hζ hav i).1
  have hβ1 : β ≤ 1 := hβ.trans P.hq_lt1.le
  have h2 : 0 ≤ (1 + ζ) ^ 2 * (1 - β) := mul_nonneg (sq_nonneg _) (by linarith)
  have hη1 : 0 ≤ 1 - η := (mul_nonneg h2 (by linarith [xiC_nn hC ht])).trans hnum
  refine ⟨fun i j => ?_, hv0, hη, fun i => ?_⟩
  · rw [Matrix.mul_diagonal]; exact mul_nonneg (kerE_nn _ _ _) (hb0 j)
  simp only [Matrix.mul_diagonal]
  by_cases hi : i ∈ st.curSt.activeSet
  swap
  · rw [sum_eq_zero fun j _ => by rw [kerE_eq, ite_eq_right fun h => hi h.1, zero_mul, zero_mul]]
    exact mul_nonneg hη1 (hv0 i).le
  have h1 : ∑ j, kerE T st i j * bT T av β st j * vT T st j ≤ (1 + ζ) ^ 2 * (1 - β) * (st.fullG i i).im := by
    rw [caps_ward h i, mul_sum, ← sum_subset (subset_univ st.curSt.activeSet) fun j _ hj => by
      rw [kerE_eq, ite_eq_right fun h => hj h.2, zero_mul, zero_mul]]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨m1, m2⟩ := h.mass j hj
    obtain ⟨a1, a2⟩ := hav j hj
    have a0 : 0 < ‖tileSiteA T st j‖ := (inv_pos.2 hC0).trans_le (h.A_lo j hj)
    have r0 : 0 ≤ (st.curSt.site j).rExact.im := (inv_pos.2 hC0).le.trans (h.r_im j hj)
    rw [kerE_eq, ite_eq_left ⟨hi, hj⟩]
    unfold bT vT
    rw [ite_eq_left hj, ite_eq_left hj]
    have e1 : av j ^ 2 / ‖tileSiteA T st j‖ ^ 2 ≤ (1 + ζ) ^ 2 := by
      rw [div_le_iff₀ (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ (a0.le.trans a1) a2 2
    have e2 : st.portMass j - β ≤ (1 - β) * st.portMass j := by nlinarith
    have e3 : 0 ≤ st.portMass j - β := by linarith
    have e4 : 0 ≤ T.t * (st.curSt.site j).rExact.im * ‖st.fullG i j‖ ^ 2 := by positivity
    calc _ = av j ^ 2 / ‖tileSiteA T st j‖ ^ 2 * (st.portMass j - β) * (T.t * (st.curSt.site j).rExact.im * ‖st.fullG i j‖ ^ 2) := by
          field_simp
      _ ≤ (1 + ζ) ^ 2 * ((1 - β) * st.portMass j) * (T.t * (st.curSt.site j).rExact.im * ‖st.fullG i j‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul e1 e2 e3 (sq_nonneg _)) e4
      _ = _ := by ring
  refine h1.trans ?_
  calc _ ≤ (1 + ζ) ^ 2 * (1 - β) * ((1 + xiC C T.t) * vT T st i) := mul_le_mul_of_nonneg_left (caps_im hC h hi) h2
    _ = (1 + ζ) ^ 2 * (1 - β) * (1 + xiC C T.t) * vT T st i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hnum (hv0 i).le

/-- The constants of the locality from the constant `C` of `PreCaps`; the ratio of the moduli is at most `2`. -/
def locT (C η t : ℝ) : LocC := locC C ((2 * C) ^ 2) (C ^ 3)⁻¹ (C ^ 3) η t

/-- **All bounds of the locality.** -/
theorem caps_locK (hC : 1 ≤ C) (h : PreCaps T C st) {av : Torus3D H.L → ℝ} {β ζ η : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ P.q) (hζ : 0 ≤ ζ)
    (hζ1 : ζ ≤ 1) (hav : AvOk T av ζ st) (hη : 0 < η) (hnum : (1 + ζ) ^ 2 * (1 - β) * (1 + xiC C T.t) ≤ 1 - η) :
    LocK (locT C η T.t) (dT H.L) (kerE T st) (bT T av β st) (vT T st) where
  con := caps_con hC h hβ0 hβ hζ hav hη hnum
  nn := kerE_nn st
  decay := kerE_decay (by linarith) h
  b0 i := (caps_b h hβ0 hβ hζ hav i).1
  b1 i := (caps_b h hβ0 hβ hζ hav i).2.trans (pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith))
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) 2)
  v0 i := (caps_v hC h i).1
  v1 i := (caps_v hC h i).2

end

end Anderson3D.Msd
