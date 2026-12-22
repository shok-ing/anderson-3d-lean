import Anderson3D.GapALegalRowEnd
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Part C, rows after a commit, part 1: comparing a row with a cut row

Replacing an inverse by an inverse on a box costs, on rows far from
the cut, an exponentially small amount plus the size of the diagonal mismatch.

* `latOp d E` : the lattice operator with diagonal `d`.
* `row_compare` : `x` is a row satisfying the equation of the inverse on `S` with diagonal `dh`.
  Its restriction to `S` differs from the row of the inverse of `latOp d E` by at most
  `cutErr * exp(-ν/4 * dist)` at every surviving column. Used with `x` = row of the cut box inverse
  (rows near a core) and with `x` = row of the inverse before the commit (rows far from all cores).
  Only entries between surviving sites of the inverse of `latOp d E` are used.
-/

namespace Anderson3D.GapCRow

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.ResetGeom
open AndersonTools

noncomputable section

variable {L : ℕ} [NeZero L]

/-- Lattice operator with diagonal `d` at energy `E`. -/
def latOp (d : Torus3D L → ℂ) (E : ℝ) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  fun k j => (if k = j then d k - (E : ℂ) else 0) - if torusAdj L k j then 1 else 0

lemma fullOp_eq_latOp (hL : 3 ≤ L) (st : GlobalStageState L) :
    st.fullOp = latOp st.physDiag st.E := by
  ext i j
  unfold GlobalStageState.fullOp latOp
  rw [torusAdj3D_eq_torusAdjMat L hL]
  simp only [torusAdjMat, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : i = j
  · simp only [h, ↓reduceIte]; ring
  · simp only [h, ↓reduceIte]; ring

lemma card_adj_le (hL : 3 ≤ L) (j : Torus3D L) :
    (Finset.univ.filter fun k : Torus3D L => torusAdj L k j).card ≤ 6 := by
  have h := negTorusAdj3D_props L hL
  refine le_of_eq_of_le ?_ (h.2.2.2.2.2 j)
  congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (h.2.2.2.1 k j).symm

lemma dR_adj {k j : Torus3D L} (h : torusAdj L k j) : dR k j = 1 := by
  have h' : torusL1Dist L k j = 1 := h
  unfold dR; rw [h']; simp

/-- Residual identity: a row `x` differs from the row of the inverse by its residual times `G`. -/
lemma row_residual {M G : Matrix (Torus3D L) (Torus3D L) ℂ} (hMG : M * G = 1)
    (x : Torus3D L → ℂ) (i l : Torus3D L) :
    x l - G i l = ∑ j, ((x ᵥ* M) j - if j = i then 1 else 0) * G j l := by
  have h1 : (x ᵥ* M) ᵥ* G = x := by rw [Matrix.vecMul_vecMul, hMG, Matrix.vecMul_one]
  have h2 : x l = ∑ j, (x ᵥ* M) j * G j l := by
    conv_lhs => rw [← h1]
    rfl
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [h2]

/-- Total size of a cut comparison: diagonal mismatch plus the exponentially small boundary part. -/
def cutErr (g ν ε R : ℝ) : ℝ := g ^ 2 * (ε + 12 * Real.exp (-(ν / 2 * R))) * Zsum (ν / 4)

lemma cutErr_nonneg {g ν ε R : ℝ} (hν : 0 < ν) (hε : 0 ≤ ε) : 0 ≤ cutErr g ν ε R := by
  unfold cutErr; have := (Zsum_pos (show 0 < ν / 4 by linarith)).le; positivity

/-- **Cut comparison, one row.** -/
theorem row_compare (hL : 3 ≤ L) {d dh : Torus3D L → ℂ} {E : ℝ}
    {G : Matrix (Torus3D L) (Torus3D L) ℂ} (hMG : latOp d E * G = 1)
    (S A : Finset (Torus3D L)) (x : Torus3D L → ℂ) {i : Torus3D L} {g ν ε R : ℝ}
    (hg : 0 ≤ g) (hν : 0 < ν) (hν1 : ν ≤ 1) (hε : 0 ≤ ε)
    (hx : ∀ j ∈ S, ∑ k, x k * latOp dh E k j = if j = i then 1 else 0) (hi : i ∈ S)
    (hterm : ∀ j ∈ S, j ∉ A → d j = dh j)
    (hact : ∀ j ∈ S, j ∈ A → ‖d j - dh j‖ ≤ ε)
    (hbd : ∀ k ∈ S, ∀ j ∉ S, torusAdj L k j → k ∈ A ∧ j ∈ A ∧ R ≤ dR i k ∧ R ≤ dR i j)
    (hxd : ∀ k ∈ A, ‖x k‖ ≤ g * Real.exp (-(ν * dR i k)))
    (hGd : ∀ j ∈ A, ∀ l ∈ A, ‖G j l‖ ≤ g * Real.exp (-(ν * dR j l)))
    {l : Torus3D L} (hl : l ∈ A) :
    ‖(if l ∈ S then x l else 0) - G i l‖ ≤ cutErr g ν ε R * Real.exp (-(ν / 4 * dR i l)) := by
  classical
  let xS : Torus3D L → ℂ := fun k => if k ∈ S then x k else 0
  -- the boundary part of the residual
  let bdy : Torus3D L → Finset (Torus3D L) := fun j =>
    Finset.univ.filter fun k => torusAdj L k j ∧ ((k ∈ S ∧ j ∉ S) ∨ (k ∉ S ∧ j ∈ S))
  have hsplit : ∀ k j, (if k ∈ S then x k else 0) * latOp d E k j =
      (if k ∈ S then x k else 0) * latOp dh E k j +
        (if k = j then (if k ∈ S then x k else 0) * (d j - dh j) else 0) := fun k j => by
    unfold latOp
    by_cases h : k = j
    · subst h; simp only [↓reduceIte]; ring
    · simp only [h, ↓reduceIte]; ring
  have hres : ∀ j, ‖(xS ᵥ* latOp d E) j - if j = i then 1 else 0‖ ≤
      (if j ∈ S ∧ j ∈ A then ε * ‖x j‖ else 0) + ∑ k ∈ bdy j, ‖x k‖ := by
    intro j
    have hval : (xS ᵥ* latOp d E) j = ∑ k, xS k * latOp d E k j := rfl
    by_cases hjS : j ∈ S
    · have h1 : (xS ᵥ* latOp d E) j - (if j = i then 1 else 0) =
          x j * (d j - dh j) + ∑ k ∈ bdy j, x k := by
        rw [hval, ← hx j hjS]
        have h2 : ∀ k, xS k * latOp d E k j - x k * latOp dh E k j =
            (if k = j then x j * (d j - dh j) else 0) + if k ∈ bdy j then x k else 0 := fun k => by
          dsimp only [xS]; rw [hsplit]
          by_cases hkS : k ∈ S
          · have hnb : k ∉ bdy j := by simp [bdy, hkS, hjS]
            by_cases hkj : k = j
            · subst hkj; simp only [hkS, hnb, ↓reduceIte]; ring
            · simp only [hkS, hnb, hkj, ↓reduceIte]; ring
          · have hkj : k ≠ j := fun h => hkS (h ▸ hjS)
            by_cases hadj : torusAdj L k j
            · have hb : k ∈ bdy j := by simp [bdy, hkS, hjS, hadj]
              simp only [hkS, hb, hkj, ↓reduceIte]; unfold latOp
              simp only [hkj, hadj, ↓reduceIte]; ring
            · have hnb : k ∉ bdy j := by simp [bdy, hadj]
              simp only [hkS, hnb, hkj, ↓reduceIte]; unfold latOp
              simp only [hkj, hadj, ↓reduceIte]; ring
        rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_add_distrib]
        simp
      rw [h1]
      refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sum_le _ _))
      by_cases hjA : j ∈ A
      · rw [ite_eq_left ⟨hjS, hjA⟩, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hact j hjS hjA) (norm_nonneg _)
      · rw [hterm j hjS hjA]; simp [hjA]
    · have hji : j ≠ i := fun h => hjS (h ▸ hi)
      have h1 : (xS ᵥ* latOp d E) j - (if j = i then 1 else 0) = ∑ k ∈ bdy j, -x k := by
        rw [hval, ite_eq_right hji, sub_zero]
        have h2 : ∀ k, xS k * latOp d E k j = if k ∈ bdy j then -x k else 0 := fun k => by
          dsimp only [xS]
          by_cases hkS : k ∈ S
          · have hkj : k ≠ j := fun h => hjS (h ▸ hkS)
            by_cases hadj : torusAdj L k j
            · have hb : k ∈ bdy j := by simp [bdy, hkS, hjS, hadj]
              simp only [hkS, hb, ↓reduceIte]; unfold latOp
              simp only [hkj, hadj, ↓reduceIte]; ring
            · have hnb : k ∉ bdy j := by simp [bdy, hadj]
              simp only [hkS, hnb, ↓reduceIte]; unfold latOp
              simp only [hkj, hadj, ↓reduceIte]; ring
          · have hnb : k ∉ bdy j := by simp [bdy, hkS, hjS]
            simp only [hkS, hnb, ↓reduceIte]; ring
        rw [Finset.sum_congr rfl fun k _ => h2 k]; simp
      rw [h1, ite_eq_right (fun h => hjS h.1), zero_add]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => norm_neg _))
  -- size of the residual
  have hbA : ∀ j, ∀ k ∈ bdy j, k ∈ A ∧ j ∈ A ∧ R ≤ dR i k ∧ dR i j ≤ dR i k + 1 := by
    intro j k hk
    obtain ⟨hadj, hc⟩ := (Finset.mem_filter.1 hk).2
    have htri : dR i j ≤ dR i k + 1 := by
      have := dR_triangle i k j; rw [dR_adj hadj] at this; exact this
    rcases hc with ⟨hkS, hjS⟩ | ⟨hkS, hjS⟩
    · obtain ⟨a, b, c, -⟩ := hbd k hkS j hjS hadj; exact ⟨a, b, c, htri⟩
    · obtain ⟨a, b, -, c⟩ := hbd j hjS k hkS ((torusAdj_comm L k j).1 hadj); exact ⟨b, a, c, htri⟩
  have hcardb : ∀ j, ((bdy j).card : ℝ) ≤ 6 := fun j => by
    have h1 : (bdy j).card ≤ 6 := (Finset.card_le_card (fun k hk =>
      Finset.mem_filter.2 ⟨Finset.mem_univ k, (Finset.mem_filter.1 hk).2.1⟩)).trans (card_adj_le hL j)
    exact_mod_cast h1
  have hres2 : ∀ j ∈ A, ‖(xS ᵥ* latOp d E) j - if j = i then 1 else 0‖ ≤
      g * (ε + 12 * Real.exp (-(ν / 2 * R))) * Real.exp (-(ν / 2 * dR i j)) := by
    intro j hjA
    refine (hres j).trans ?_
    have h1 : (if j ∈ S ∧ j ∈ A then ε * ‖x j‖ else 0) ≤ g * ε * Real.exp (-(ν / 2 * dR i j)) := by
      split_ifs
      · have h2 : Real.exp (-(ν * dR i j)) ≤ Real.exp (-(ν / 2 * dR i j)) :=
          Real.exp_le_exp.2 (by nlinarith [dR_nonneg i j])
        calc ε * ‖x j‖ ≤ ε * (g * Real.exp (-(ν / 2 * dR i j))) :=
              mul_le_mul_of_nonneg_left ((hxd j hjA).trans (mul_le_mul_of_nonneg_left h2 hg)) hε
          _ = _ := by ring
      · positivity
    have h3 : ∑ k ∈ bdy j, ‖x k‖ ≤
        6 * (2 * g * Real.exp (-(ν / 2 * R)) * Real.exp (-(ν / 2 * dR i j))) := by
      have hpt : ∀ k ∈ bdy j, ‖x k‖ ≤
          2 * g * Real.exp (-(ν / 2 * R)) * Real.exp (-(ν / 2 * dR i j)) := fun k hk => by
        obtain ⟨hkA, -, hR, htri⟩ := hbA j k hk
        refine (hxd k hkA).trans ?_
        have h4 : Real.exp (-(ν * dR i k)) ≤
            Real.exp (ν / 2) * (Real.exp (-(ν / 2 * R)) * Real.exp (-(ν / 2 * dR i j))) := by
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by nlinarith)
        have h5 : Real.exp (ν / 2) ≤ 2 := by
          have h6 : Real.exp (ν / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
          have h7 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2)]
        calc g * Real.exp (-(ν * dR i k))
            ≤ g * (2 * (Real.exp (-(ν / 2 * R)) * Real.exp (-(ν / 2 * dR i j)))) :=
              mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_right h5 (by positivity))) hg
          _ = _ := by ring
      refine (Finset.sum_le_card_nsmul _ _ _ hpt).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcardb j) (by positivity)
    calc _ ≤ g * ε * Real.exp (-(ν / 2 * dR i j)) +
          6 * (2 * g * Real.exp (-(ν / 2 * R)) * Real.exp (-(ν / 2 * dR i j))) := add_le_add h1 h3
      _ = _ := by ring
  have hres0 : ∀ j, j ∉ A → ((xS ᵥ* latOp d E) j - if j = i then 1 else 0) = 0 := by
    intro j hjA
    refine norm_le_zero_iff.1 ((hres j).trans ?_)
    have hb : bdy j = ∅ := Finset.eq_empty_of_forall_notMem fun k hk => hjA (hbA j k hk).2.1
    rw [hb]; simp [hjA]
  -- summation
  have hC0 : 0 ≤ g * (ε + 12 * Real.exp (-(ν / 2 * R))) := by positivity
  have hterm2 : ∀ j, ‖((xS ᵥ* latOp d E) j - if j = i then 1 else 0) * G j l‖ ≤
      g ^ 2 * (ε + 12 * Real.exp (-(ν / 2 * R))) * Real.exp (-(ν / 4 * dR i l)) *
        Real.exp (-(ν / 4 * dR i j)) := by
    intro j
    by_cases hjA : j ∈ A
    · rw [norm_mul]
      have h5 : Real.exp (-(ν / 2 * dR i j)) * Real.exp (-(ν * dR j l)) ≤
          Real.exp (-(ν / 4 * dR i l)) * Real.exp (-(ν / 4 * dR i j)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_le_mul_of_nonneg_left (dR_triangle i j l) hν.le,
          mul_nonneg hν.le (dR_nonneg j l)]
      calc _ ≤ g * (ε + 12 * Real.exp (-(ν / 2 * R))) * Real.exp (-(ν / 2 * dR i j)) *
            (g * Real.exp (-(ν * dR j l))) :=
            mul_le_mul (hres2 j hjA) (hGd j hjA l hl) (norm_nonneg _) (by positivity)
        _ = g ^ 2 * (ε + 12 * Real.exp (-(ν / 2 * R))) *
            (Real.exp (-(ν / 2 * dR i j)) * Real.exp (-(ν * dR j l))) := by ring
        _ ≤ g ^ 2 * (ε + 12 * Real.exp (-(ν / 2 * R))) *
            (Real.exp (-(ν / 4 * dR i l)) * Real.exp (-(ν / 4 * dR i j))) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = _ := by ring
    · rw [hres0 j hjA, zero_mul, norm_zero]; positivity
  calc ‖(if l ∈ S then x l else 0) - G i l‖
      = ‖∑ j, ((xS ᵥ* latOp d E) j - if j = i then 1 else 0) * G j l‖ := by
        rw [← row_residual hMG xS i l]
    _ ≤ ∑ j, ‖((xS ᵥ* latOp d E) j - if j = i then 1 else 0) * G j l‖ := norm_sum_le _ _
    _ ≤ ∑ j, g ^ 2 * (ε + 12 * Real.exp (-(ν / 2 * R))) * Real.exp (-(ν / 4 * dR i l)) *
        Real.exp (-(ν / 4 * dR i j)) := Finset.sum_le_sum fun j _ => hterm2 j
    _ = g ^ 2 * (ε + 12 * Real.exp (-(ν / 2 * R))) * Real.exp (-(ν / 4 * dR i l)) *
        ∑ j, Real.exp (-(ν / 4 * dR i j)) := (Finset.mul_sum _ _ _).symm
    _ ≤ g ^ 2 * (ε + 12 * Real.exp (-(ν / 2 * R))) * Real.exp (-(ν / 4 * dR i l)) * Zsum (ν / 4) :=
        mul_le_mul_of_nonneg_left (sum_exp_le (by linarith) i) (by positivity)
    _ = _ := by unfold cutErr; ring

end

end Anderson3D.GapCRow
