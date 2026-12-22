import Anderson3D.GapLocBox
import Anderson3D.GapTransWood
import Anderson3D.TrialUpdates

/-!
# Closeness of the entering inverses, row form

At an energy `E` of the cell, the rows of the lattice inverse with the
exact entering data and of the box inverse with the stored data at the representative energy `e` are
close in `ℓ²` over the active sites.

* `cut_row_sq`: Ward bound of a row of a box inverse, `∑ ‖G i j‖² ≤ 6 / c²`.
* `ent_rows`: `RowNr`, entry bounds and the tail of the box row, under explicit numerical conditions.
-/

namespace Anderson3D.GapLoc

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.ResetGeom Anderson3D.GapALegal Anderson3D.GapCRow
open AndersonTools

noncomputable section

variable {L : ℕ} [NeZero L]

lemma cutMat_transpose (Q : Finset (Torus3D L)) (y : Torus3D L → ℂ) (E : ℝ) :
    (cutSchrodingerMat L Q y E)ᵀ = cutSchrodingerMat L Q y E := by
  ext i j
  simp only [Matrix.transpose_apply, cutSchrodingerMat]
  have h1 : torusAdj L j.1 i.1 ↔ torusAdj L i.1 j.1 := by
    unfold torusAdj; rw [torusL1Dist_comm]
  by_cases h : i = j
  · subst h; rfl
  · have h' : ¬ j = i := fun h' => h h'.symm
    simp only [h, h', ↓reduceIte, h1]

/-- Off-diagonal part of the box operator. -/
def cutHop (Q : Finset (Torus3D L)) : Matrix {x // x ∈ Q} {x // x ∈ Q} ℂ :=
  Matrix.of fun i j => -(if torusAdj L i.1 j.1 then 1 else 0)

lemma cutHop_herm (Q : Finset (Torus3D L)) : (cutHop Q).IsHermitian := by
  ext a b
  have h1 : torusAdj L b.1 a.1 ↔ torusAdj L a.1 b.1 := by unfold torusAdj; rw [torusL1Dist_comm]
  rw [Matrix.conjTranspose_apply]
  simp only [cutHop, Matrix.of_apply, h1]
  split_ifs <;> simp

lemma cutHop_eq (Q : Finset (Torus3D L)) (y : Torus3D L → ℂ) (E : ℝ) :
    cutHop Q - (E : ℂ) • 1 - Matrix.diagonal (fun k : {x // x ∈ Q} => -y k.1) =
      cutSchrodingerMat L Q y E := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
    cutSchrodingerMat, cutHop, Matrix.of_apply, smul_eq_mul]
  by_cases h : a = b
  · simp only [h, ↓reduceIte]; ring
  · simp only [h, ↓reduceIte]; ring

/-- **Ward bound of a row of a box inverse.** -/
theorem cut_row_sq (Q A : Finset (Torus3D L)) (y : Torus3D L → ℂ) (E : ℝ) {c g : ℝ}
    (hU : IsUnit (cutSchrodingerMat L Q y E).det) (hreal : ∀ x ∈ Q, x ∉ A → (y x).im = 0)
    (hdamp : ∀ x ∈ Q, x ∈ A → c ≤ -(y x).im) (hg : 0 ≤ g) {i : Torus3D L}
    (hii : ‖cutExt Q y E i i‖ ≤ g) : c * ∑ j ∈ A, ‖cutExt Q y E i j‖ ^ 2 ≤ g := by
  classical
  by_cases hi : i ∈ Q
  swap
  · have h0 : ∀ j, cutExt Q y E i j = 0 := fun j => by simp [cutExt, hi]
    simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero]
    exact hg
  set M := cutSchrodingerMat L Q y E with hM
  have hMeq := cutHop_eq Q y E
  have hsym : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hM, cutMat_transpose]
  have hw := (TrialUpdates.ward_complex_symm_entry_eq (cutHop_herm Q) E hsym
    (by rw [hMeq]; exact Matrix.mul_nonsing_inv _ hU) (by rw [hMeq]; exact Matrix.nonsing_inv_mul _ hU)
    ⟨i, hi⟩ ⟨i, hi⟩).2
  have hext : ∀ k : {x // x ∈ Q}, cutExt Q y E i k.1 = M⁻¹ ⟨i, hi⟩ k := fun k => by
    unfold cutExt; rw [dite_eq_left ⟨hi, k.2⟩]
  have hw' : (M⁻¹ ⟨i, hi⟩ ⟨i, hi⟩).im = ∑ k : {x // x ∈ Q}, (-y k.1).im * ‖cutExt Q y E i k.1‖ ^ 2 := by
    have h2 : ((M⁻¹ ⟨i, hi⟩ ⟨i, hi⟩).im : ℂ) =
        ((∑ k : {x // x ∈ Q}, (-y k.1).im * ‖cutExt Q y E i k.1‖ ^ 2 : ℝ) : ℂ) := by
      rw [hw]; push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hext j, mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    exact_mod_cast h2
  have hs : ∑ j ∈ A, ‖cutExt Q y E i j‖ ^ 2 = ∑ j ∈ A ∩ Q, ‖cutExt Q y E i j‖ ^ 2 :=
    (Finset.sum_subset Finset.inter_subset_left fun j hj hj' => by
      have : j ∉ Q := fun h => hj' (Finset.mem_inter.2 ⟨hj, h⟩)
      simp [cutExt, this]).symm
  have hle : c * ∑ j ∈ A ∩ Q, ‖cutExt Q y E i j‖ ^ 2 ≤ ∑ j ∈ Q, (-y j).im * ‖cutExt Q y E i j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun j hj hj' => ?_)
    · obtain ⟨hA, hQ⟩ := Finset.mem_inter.1 hj
      exact mul_le_mul_of_nonneg_right (by rw [Complex.neg_im]; exact hdamp j hQ hA) (sq_nonneg _)
    · have hA : j ∉ A := fun h => hj' (Finset.mem_inter.2 ⟨h, hj⟩)
      rw [Complex.neg_im, hreal j hj hA]; simp
  rw [hs]
  refine hle.trans ?_
  rw [← Finset.sum_coe_sort Q, ← hw', ← hext]
  exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hii)

lemma vecNorm_mask_le (A : Finset (Torus3D L)) (x : Torus3D L → ℂ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∑ j ∈ A, ‖x j‖ ^ 2 ≤ b ^ 2) : Traces.vecNorm (GapTrans.mask A x) ≤ b := by
  have h1 : ∑ j, ‖GapTrans.mask A x j‖ ^ 2 = ∑ j ∈ A, ‖x j‖ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A)]
    have e1 : ∑ j ∈ Finset.univ.filter (· ∈ A), ‖GapTrans.mask A x j‖ ^ 2 = ∑ j ∈ A, ‖x j‖ ^ 2 := by
      refine Finset.sum_congr (by ext; simp) fun j hj => ?_
      simp only [GapTrans.mask, hj, ↓reduceIte]
    have e2 : ∑ j ∈ Finset.univ.filter (¬ · ∈ A), ‖GapTrans.mask A x j‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [GapTrans.mask, (Finset.mem_filter.1 hj).2]
    rw [e1, e2, add_zero]
  unfold Traces.vecNorm Traces.vecNormSq
  rw [h1]
  exact Real.sqrt_le_iff.2 ⟨hb, h⟩

/-- **Closeness of the entering inverses, row form.**  `A` active sites, `d` the exact diagonal at
the energy `E`, `y` the stored one, `G` the lattice inverse at `E`; `e` the representative energy. -/
theorem ent_rows {kf : Factor} (st : GlobalStageState L) (B : Finset (Torus3D L)) (d y : Torus3D L → ℂ) {E e : ℝ}
    {G : Matrix (Torus3D L) (Torus3D L) ℂ} {b c ν ε ρ δ X η : ℝ} {K : ℕ}
    (hL : 4 * (Nat.ceil (2 * b) + 2) + 2 < L) (hb : 0 ≤ b) (hc : 0 < c) (hc12 : c ≤ 12)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hνc : ν ≤ c / 48) (hνb : 2 * ν * b ≤ 1) (hε : 0 ≤ ε)
    (hMG : latOp d E * G = 1)
    (hdec : ∀ i ∈ st.activeSet, ∀ j ∈ st.activeSet, ‖G i j‖ ≤ 6 / c * Real.exp (-(ν * dR i j)))
    (hward : ∀ i ∈ st.activeSet, c * ∑ j ∈ st.activeSet, ‖G i j‖ ^ 2 ≤ ‖G i i‖)
    (hmet : ∀ x z : Torus3D L, (torusL1Dist L x z : ℝ) / 2 - b ≤ collapsedDist L st.terminalSet x z)
    (hreal : ∀ x ∈ trimBox B st, x ∉ st.activeSet → (y x).im = 0)
    (hdamp : ∀ x ∈ trimBox B st, x ∈ st.activeSet → c ≤ -(y x).im)
    (hterm : ∀ x ∈ trimBox B st, x ∉ st.activeSet → d x = y x)
    (hprec : ∀ x ∈ trimBox B st, x ∈ st.activeSet → ‖d x - y x‖ ≤ ε)
    (hδ : 0 < δ) (hK : 6 / c ≤ (K : ℝ) * δ)
    (hs : Replay.sameCell (boxCuts kf (trimBox B st) st.activeSet y K δ) E e)
    (hE : E ∉ boxCuts kf (trimBox B st) st.activeSet y K δ)
    (he : e ∉ boxCuts kf (trimBox B st) st.activeSet y K δ)
    (hη : 0 ≤ η) (hX2 : 6 / c ^ 2 ≤ (X ^ 2) ^ 2)
    (hsmall : 2 * (cutErr (6 / c) ν ε (ρ - (2 * b + 2)) ^ 2 * Zsum (ν / 2)) +
      2 * ((trimBox B st).card *
        ((trimBox B st).card ^ 2 * (Real.sqrt 2 * (trimBox B st).card * δ)) ^ 2) ≤ (X ^ 2 * η) ^ 2)
    {i : Torus3D L} (hiA : i ∈ st.activeSet) (hρ : 2 * b + 1 < ρ) (hi : ∀ v, dR i v < ρ → v ∈ B) :
    GapTrans.RowNr X η 2 (GapTrans.mask st.activeSet (G i))
      (GapTrans.mask st.activeSet (cutExt (trimBox B st) y e i)) := by
  classical
  set Q := trimBox B st with hQ
  set A := st.activeSet with hA
  have hg : 0 < 6 / c := by positivity
  have hBd := fun p : ℝ => box_ext_decay st B y p hL hc hc12 hν.le hνc hνb hmet hreal hdamp
  have hent : ∀ (p : ℝ), ∀ a ∈ A, ∀ j ∈ A, ‖cutExt Q y p a j‖ ≤ 6 / c := fun p a ha j hj =>
    ((hBd p).2 a ha j hj).trans (mul_le_of_le_one_right hg.le (Real.exp_le_one_iff.2 (by
      have := mul_nonneg hν.le (dR_nonneg a j); linarith)))
  have hGii : ‖G i i‖ ≤ 6 / c := (hdec i hiA i hiA).trans
    (mul_le_of_le_one_right hg.le (Real.exp_le_one_iff.2 (by
      have := mul_nonneg hν.le (dR_nonneg i i); linarith)))
  have hrow : ∀ {S : ℝ}, c * S ≤ 6 / c → S ≤ (X ^ 2) ^ 2 := fun {S} h => by
    refine le_trans ?_ hX2
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left h hc.le
    rw [mul_div_cancel₀ _ hc.ne'] at h1
    linarith [show S * c ^ 2 = c * (c * S) by ring]
  refine ⟨vecNorm_mask_le A _ (by positivity) (hrow ((hward i hiA).trans hGii)),
    vecNorm_mask_le A _ (by positivity) (hrow (cut_row_sq Q A y e (hBd e).1 hreal hdamp hg.le
      (hent e i hiA i hiA))), ?_⟩
  have hsub : GapTrans.mask A (G i) - GapTrans.mask A (cutExt Q y e i) =
      GapTrans.mask A (fun j => G i j - cutExt Q y e i j) := by
    funext j; simp only [Pi.sub_apply, GapTrans.mask]; split_ifs <;> simp
  rw [hsub]
  refine vecNorm_mask_le A _ (by positivity) (le_trans ?_ hsmall)
  have h1 : ∑ j ∈ A, ‖cutExt Q y E i j - G i j‖ ^ 2 ≤
      cutErr (6 / c) ν ε (ρ - (2 * b + 2)) ^ 2 * Zsum (ν / 2) := by
    have := row_sq_le_of_decay A (fun j => cutExt Q y E i j - G i j) i (ν := ν / 4) (by positivity)
      (fun j hj => box_compare st B d y E hL hb hc hc12 hν hν1 hνc hνb hε hMG hdec hmet hreal hdamp
        hterm hprec hiA hρ hi hj)
    rwa [show 2 * (ν / 4) = ν / 2 by ring] at this
  have hvar : ∀ j ∈ A, ‖cutExt Q y E i j - cutExt Q y e i j‖ ≤
      (Q.card : ℝ) ^ 2 * (Real.sqrt 2 * Q.card * δ) := fun j hj => by
    have := box_energy_var Q A y y (g := 6 / c) (v := 0) hδ hg.le le_rfl hK (fun p => (hBd p).1)
      (fun p => (hBd p).1) hent hent (fun _ _ _ => rfl) (fun _ _ _ => by simp) hs hE he hiA hj
    simpa using this
  have h2 : ∑ j ∈ A, ‖cutExt Q y E i j - cutExt Q y e i j‖ ^ 2 ≤
      Q.card * ((Q.card : ℝ) ^ 2 * (Real.sqrt 2 * Q.card * δ)) ^ 2 := by
    have e1 : ∑ j ∈ A, ‖cutExt Q y E i j - cutExt Q y e i j‖ ^ 2 =
        ∑ j ∈ A ∩ Q, ‖cutExt Q y E i j - cutExt Q y e i j‖ ^ 2 :=
      (Finset.sum_subset Finset.inter_subset_left fun j hj hj' => by
        have : j ∉ Q := fun h => hj' (Finset.mem_inter.2 ⟨hj, h⟩)
        simp [cutExt, this]).symm
    rw [e1]
    refine (Finset.sum_le_card_nsmul _ _ _ fun j hj =>
      pow_le_pow_left₀ (norm_nonneg _) (hvar j (Finset.mem_inter.1 hj).1) 2).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  calc ∑ j ∈ A, ‖G i j - cutExt Q y e i j‖ ^ 2
      ≤ ∑ j ∈ A, (2 * ‖cutExt Q y E i j - G i j‖ ^ 2 +
          2 * ‖cutExt Q y E i j - cutExt Q y e i j‖ ^ 2) := Finset.sum_le_sum fun j _ => by
        have h3 : ‖G i j - cutExt Q y e i j‖ ≤ ‖cutExt Q y E i j - G i j‖ +
            ‖cutExt Q y E i j - cutExt Q y e i j‖ := by
          rw [norm_sub_rev (cutExt Q y E i j) (G i j)]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        nlinarith [sq_nonneg (‖cutExt Q y E i j - G i j‖ - ‖cutExt Q y E i j - cutExt Q y e i j‖)]
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        linarith

/-- Tail of a row of the box inverse beyond the distance `r`. -/
theorem ent_tail (st : GlobalStageState L) (B : Finset (Torus3D L)) (y : Torus3D L → ℂ) (e : ℝ)
    {b c ν r z : ℝ} (hL : 4 * (Nat.ceil (2 * b) + 2) + 2 < L) (hc : 0 < c) (hc12 : c ≤ 12)
    (hν : 0 < ν) (hνc : ν ≤ c / 48) (hνb : 2 * ν * b ≤ 1)
    (hmet : ∀ x z : Torus3D L, (torusL1Dist L x z : ℝ) / 2 - b ≤ collapsedDist L st.terminalSet x z)
    (hreal : ∀ x ∈ trimBox B st, x ∉ st.activeSet → (y x).im = 0)
    (hdamp : ∀ x ∈ trimBox B st, x ∈ st.activeSet → c ≤ -(y x).im) (hz : 0 ≤ z)
    (hsmall : (6 / c * Real.exp (-(ν / 2 * r))) ^ 2 * Zsum ν ≤ z ^ 2)
    {i : Torus3D L} (hiA : i ∈ st.activeSet) {R : Finset (Torus3D L)}
    (hR : ∀ j ∈ st.activeSet, dR i j < r → j ∈ R) :
    Traces.vecNorm (GapTrans.mask (st.activeSet \ R) (cutExt (trimBox B st) y e i)) ≤ z := by
  classical
  have hBd := box_ext_decay st B y e hL hc hc12 hν.le hνc hνb hmet hreal hdamp
  refine vecNorm_mask_le _ _ hz (le_trans ?_ hsmall)
  have := row_sq_le_of_decay (st.activeSet \ R) (cutExt (trimBox B st) y e i) i (ν := ν / 2)
    (C := 6 / c * Real.exp (-(ν / 2 * r))) (by positivity) (fun j hj => by
      obtain ⟨hjA, hjR⟩ := Finset.mem_sdiff.1 hj
      have hd : r ≤ dR i j := not_lt.1 fun h => hjR (hR j hjA h)
      refine (hBd.2 i hiA j hjA).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      nlinarith)
  rwa [show 2 * (ν / 2) = ν by ring] at this

end

end Anderson3D.GapLoc
