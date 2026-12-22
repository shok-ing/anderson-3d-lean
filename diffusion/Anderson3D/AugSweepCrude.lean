import Anderson3D.AugSweepIface
import Anderson3D.AugSweepKer

/-!
# The augmented sweep, part 8: the crude bound of one record

The crude bound of a record. It is used for retries, and for a committed first trial after its first
violation. There only the bounds `PreCaps` hold. The record is the difference of two bounded kernels:

`J_il = |H'_il|^2 - |H_il|^2 - M_ix θ M_xl` on the surviving indices, `0` elsewhere.

So its norm is bounded by the row sums of `|H|^2` and `|H'|^2`. No coefficient of the update, no fourth sum and no
weighted entry is used, and no power of `t` is lost.

* `PreCaps.row`: `t ∑_j |G_ij|^2 ≤ C^2 / q` from the Ward identity.
* `crude_record`: the bound of the record for abstract kernels.
* `PreCaps.ker`, `PreCaps.stack_row`: the row bound of the stacked kernel.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile
open AndersonTools
open AndersonTools.Traces (OpNormLe)

noncomputable section

section Row

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {st : TileExecState P H T} {C : ℝ}

/-- **Row bound at a state with `PreCaps`.** -/
theorem PreCaps.row (h : PreCaps T C st) (hC : 0 < C) {i : Torus3D H.L} (hi : i ∈ st.curSt.activeSet) :
    T.t * ∑ x ∈ st.curSt.activeSet, ‖st.fullG i x‖ ^ 2 ≤ C ^ 2 / P.q := by
  let H₀ : Matrix (Torus3D H.L) (Torus3D H.L) ℂ :=
    -Operator.torusAdj3D H.L + Matrix.diagonal (fun x => ((st.curSt.site x).a : ℂ))
  let d : Torus3D H.L → ℂ := fun x =>
    match (st.curSt.site x).kind with
    | .terminal => 0
    | _ => ((st.portMass x * T.t : ℝ) : ℂ) * (st.curSt.site x).rExact
  have hH₀_herm : H₀.IsHermitian := by
    have hdiag : (Matrix.diagonal (fun x : Torus3D H.L => ((st.curSt.site x).a : ℂ))).IsHermitian := by
      change (Matrix.diagonal (fun x : Torus3D H.L => ((st.curSt.site x).a : ℂ)))ᴴ = _
      ext u v; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases huv : u = v
      · subst huv; simp [Complex.conj_ofReal]
      · simp [huv, Ne.symm huv]
    exact (Operator.torusAdj3D_isHermitian H.L).neg.add hdiag
  have hop : tilePhysOp T st = H₀ - (st.curSt.E : ℂ) • 1 - Matrix.diagonal d := by
    ext u v
    simp only [tilePhysOp, H₀, d, tilePhysDiag, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv; simp only [ite_true]; cases (st.curSt.site u).kind <;> simp <;> ring
    · simp only [ite_eq_right huv]; ring
  have hHG' : (H₀ - (st.curSt.E : ℂ) • 1 - Matrix.diagonal d) * st.fullG = 1 := by
    rw [← hop]; exact h.inv
  have hGH' : st.fullG * (H₀ - (st.curSt.E : ℂ) • 1 - Matrix.diagonal d) = 1 := by
    rw [← Matrix.inv_eq_right_inv hHG']
    exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hHG')
  have hw := (TrialUpdates.ward_complex_symm_entry_eq hH₀_herm st.curSt.E h.symm hHG' hGH' i i).1
  have hrew : (st.fullG i i).im = ∑ x : Torus3D H.L, (d x).im * ‖st.fullG i x‖ ^ 2 := by
    have h1 := congrArg Complex.re hw
    have hmul_im : ∀ x : Torus3D H.L, ((d x).im : ℂ) * star (st.fullG i x) * st.fullG i x =
        (((d x).im * ‖st.fullG i x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [mul_assoc, Complex.star_def, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
    have hrhs : (∑ x : Torus3D H.L, ((d x).im : ℂ) * star (st.fullG i x) * st.fullG i x).re =
        ∑ x : Torus3D H.L, (d x).im * ‖st.fullG i x‖ ^ 2 := by
      simp_rw [hmul_im, ← Complex.ofReal_sum, Complex.ofReal_re]
    rw [Complex.ofReal_re, hrhs] at h1
    exact h1
  have ht0 := T.t_pos
  have hq0 := P.hq0
  have hdlow : ∀ x ∈ st.curSt.activeSet, P.q * T.t * C⁻¹ ≤ (d x).im := fun x hx => by
    have hnot : (st.curSt.site x).kind ≠ .terminal := (Finset.mem_filter.mp hx).2
    have hdim : (d x).im = st.portMass x * T.t * (st.curSt.site x).rExact.im := by
      dsimp only [d]; cases hk : (st.curSt.site x).kind with
      | terminal => exact absurd hk hnot
      | coupled => simp
      | auxiliary => simp
    rw [hdim]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (h.mass x hx).1 ht0.le) (h.r_im x hx) (inv_nonneg.2 hC.le)
      (mul_nonneg (hq0.le.trans (h.mass x hx).1) ht0.le)
  have hsum : P.q * T.t * C⁻¹ * ∑ x ∈ st.curSt.activeSet, ‖st.fullG i x‖ ^ 2 ≤ (st.fullG i i).im := by
    rw [hrew, Finset.mul_sum]
    refine (Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hdlow x hx) (sq_nonneg _)).trans
      (Finset.sum_le_univ_sum_of_nonneg fun x => ?_)
    by_cases hx : x ∈ st.curSt.activeSet
    · exact mul_nonneg (le_trans (by positivity) (hdlow x hx)) (sq_nonneg _)
    · have hk : (st.curSt.site x).kind = .terminal := by
        by_contra hk; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      have hd0 : d x = 0 := by dsimp only [d]; rw [hk]
      rw [hd0, Complex.zero_im, zero_mul]
  have hG : (st.fullG i i).im ≤ C := ((Complex.im_le_norm _)).trans (h.entry i hi i hi)
  rw [le_div_iff₀ hq0]
  have h2 := mul_le_mul_of_nonneg_left (hsum.trans hG) hC.le
  calc _ = C * (P.q * T.t * C⁻¹ * ∑ x ∈ st.curSt.activeSet, ‖st.fullG i x‖ ^ 2) := by field_simp
    _ ≤ C * C := h2
    _ = _ := (sq C).symm

/-- The site kernel of a state with `PreCaps`. The fourth sum is the trivial one. -/
theorem PreCaps.ker (h : PreCaps T C st) (hC : 0 < C) :
    Ker (rawH T st) (Real.sqrt T.t * C) (C ^ 2 / P.q) ((Real.sqrt T.t * C) ^ 2 * (C ^ 2 / P.q))
      (Traces.hsNorm (rawH T st)) := by
  have hq0 := P.hq0
  have ht0 := T.t_pos
  have hent : ∀ x y, ‖rawH T st x y‖ ≤ Real.sqrt T.t * C := fun x y => by
    unfold rawH
    split_ifs with hxy
    · rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (h.entry x hxy.1 y hxy.2) (Real.sqrt_nonneg _)
    · rw [norm_zero]; positivity
  have hrow : ∀ x, ∑ y, ‖rawH T st x y‖ ^ 2 ≤ C ^ 2 / P.q := fun x => by
    by_cases hx : x ∈ st.curSt.activeSet
    · refine le_trans (le_of_eq ?_) (h.row hC hx)
      rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ st.curSt.activeSet)]
      have h0 : ∑ y ∈ Finset.univ.filter (¬ · ∈ st.curSt.activeSet), ‖rawH T st x y‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun y hy => by
          unfold rawH
          simp only [(Finset.mem_filter.1 hy).2, and_false, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]
      rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun y hy => ?_
      unfold rawH
      simp only [hx, hy, and_self, ↓reduceIte]
      rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht0.le]
    · refine (Finset.sum_eq_zero fun y _ => ?_).trans_le (by positivity)
      unfold rawH
      simp only [hx, false_and, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  refine ⟨by positivity, by positivity, by positivity, fun x y => ?_, hent, hrow, fun x => ?_, Traces.opNormLe_hsNorm _⟩
  · have hs : st.fullG x y = st.fullG y x := congrFun (congrFun h.symm y) x
    unfold rawH
    simp only [hs, and_comm]
  · calc ∑ y, ‖rawH T st x y‖ ^ 4 ≤ ∑ y, (Real.sqrt T.t * C) ^ 2 * ‖rawH T st x y‖ ^ 2 :=
          Finset.sum_le_sum fun y _ => by
            rw [show ‖rawH T st x y‖ ^ 4 = ‖rawH T st x y‖ ^ 2 * ‖rawH T st x y‖ ^ 2 by ring]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hent x y) 2) (sq_nonneg _)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hrow x) (by positivity)

/-- Row bound of the stacked kernel. -/
theorem PreCaps.stack_row (h : PreCaps T C st) (hC : 0 < C) {ι : Type*} [Fintype ι]
    {U : Matrix ι (Torus3D H.L) ℂ} {b : ℝ} (hU : Stack U b) (i : ι) :
    ∑ j, ‖(U * rawH T st * Uᵀ) i j‖ ^ 2 ≤ b ^ 4 * (C ^ 2 / P.q) := Ker.H_row (h.ker hC) hU i

end Row

section Record

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The crude bound of a record.** `K`, `K'` are the stacked kernels before and after the slot, `x` the pivot, `θ`
its corrected weight, `S` the surviving indices. -/
theorem crude_record {κ : ℂ →+* ℂ} (iso : ∀ z, ‖κ z‖ = ‖z‖) {K K' : Matrix ι ι ℂ} {R ϑ : ℝ} {θ : ℂ} (S : Finset ι)
    (hR : 0 ≤ R) (hθ : ‖θ‖ ≤ ϑ) (symm : ∀ i j, K i j = K j i) (symm' : ∀ i j, K' i j = K' j i)
    (hK : ∀ i, ∑ j, ‖K i j‖ ^ 2 ≤ R) (hK' : ∀ i, ∑ j, ‖K' i j‖ ^ 2 ≤ R) (x : ι) :
    OpNormLe (fun i j => if i ∈ S ∧ j ∈ S then K' i j * κ (K' i j) - K i j * κ (K i j) -
      K i x * κ (K i x) * θ * (K x j * κ (K x j)) else 0 : Matrix ι ι ℂ) (2 * R + R * ϑ * R) := by
  have hϑ : 0 ≤ ϑ := (norm_nonneg _).trans hθ
  have hB : 0 ≤ 2 * R + R * ϑ * R := by positivity
  have hsq : ∀ z : ℂ, ‖z * κ z‖ = ‖z‖ ^ 2 := fun z => by rw [norm_mul, iso, sq]
  have hent : ∀ i j, ‖(if i ∈ S ∧ j ∈ S then K' i j * κ (K' i j) - K i j * κ (K i j) -
      K i x * κ (K i x) * θ * (K x j * κ (K x j)) else 0 : ℂ)‖ ≤
      ‖K' i j‖ ^ 2 + ‖K i j‖ ^ 2 + ‖K i x‖ ^ 2 * ϑ * ‖K x j‖ ^ 2 := fun i j => by
    split_ifs
    · refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans_eq (by rw [hsq, hsq])) ?_)
      rw [norm_mul, norm_mul, hsq, hsq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ (sq_nonneg _)) (sq_nonneg _)
    · rw [norm_zero]; positivity
  have hone : ∀ i, ‖K i x‖ ^ 2 ≤ R := fun i =>
    (Finset.single_le_sum (f := fun j => ‖K i j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans (hK i)
  have hrow : ∀ i, ∑ j, (‖K' i j‖ ^ 2 + ‖K i j‖ ^ 2 + ‖K i x‖ ^ 2 * ϑ * ‖K x j‖ ^ 2) ≤ 2 * R + R * ϑ * R := fun i => by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ‖K i x‖ ^ 2 * ϑ * ∑ j, ‖K x j‖ ^ 2 ≤ R * ϑ * R :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hone i) hϑ) (hK x) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity)
    linarith [hK i, hK' i]
  have h1 := SweepCommit.schur_test_opNorm (fun i j => if i ∈ S ∧ j ∈ S then K' i j * κ (K' i j) -
      K i j * κ (K i j) - K i x * κ (K i x) * θ * (K x j * κ (K x j)) else 0 : Matrix ι ι ℂ) hB hB
    (fun i => (Finset.sum_le_sum fun j _ => hent i j).trans (hrow i))
    (fun j => (Finset.sum_le_sum fun i _ => hent i j).trans (by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (hrow j)
      rw [symm' i j, symm i j, symm i x, symm x j]; ring))
  rwa [Real.sqrt_mul_self hB] at h1

end Record

end

end Anderson3D.AugSweep
