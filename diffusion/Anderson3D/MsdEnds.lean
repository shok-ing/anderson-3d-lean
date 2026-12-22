import Anderson3D.MsdLocState
import Anderson3D.MsdLocStage
import Anderson3D.MsdSlot

/-!
# The two ends of a group of stages

Moment proof, step 15: from the potential with cuts to `momSt` and `fwdSt`, for one state.

* `pot_congr`: the potential depends on the diagonal only at columns where the kernel does not vanish.
* `pot_cls`: the class of the potential of a contraction, with the constant `2 C λ K`, `λ = lamC (up / lo) η K bm (p + 1)`.
* `pot_inflate`: a diagonal `b ≤ b' ≤ (1 + ζ)² b` changes the weighted potential by at most `24 C⁴ λ² K² bm ζ` times the size.
* **`end_mom`**: at the end of a group the diagonal is `0`, and `momSt` is at most `C₁` times the weighted potential.
* **`start_fwd`**: at the start of a group the weighted potential for the moduli `av` is at most `C₁ fwdSt`, up to `endErr ζ (momSt + L³)`.
  Only the contraction for the diagonal with the moduli `av` is needed.
-/

namespace Anderson3D.Msd

open Finset
open Anderson3D.StageState
open scoped BigOperators Matrix

noncomputable section

set_option linter.unusedSectionVars false

section Abstract

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The potential sees the diagonal only at columns where the kernel does not vanish. -/
lemma pot_congr {M : Matrix V V ℝ} {b b' : V → ℝ} (h : ∀ j, b j = b' j ∨ ∀ i, M i j = 0) : pot M b = pot M b' := by
  have e : M * Matrix.diagonal b = M * Matrix.diagonal b' := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
    rcases h j with h | h
    · rw [h]
    · rw [h i, zero_mul, zero_mul]
  unfold pot
  rw [e]

/-- A smaller diagonal keeps the contraction. -/
lemma Con.diag_le {M : Matrix V V ℝ} {b b' v : V → ℝ} {η : ℝ} (h : Con (M * Matrix.diagonal b') v η) (hM : ∀ i j, 0 ≤ M i j)
    (hb : ∀ i, 0 ≤ b i) (hbb : ∀ i, b i ≤ b' i) : Con (M * Matrix.diagonal b) v η :=
  ⟨mul_diag_nn hM hb, h.v0, h.η0, fun i => (sum_le_sum fun j _ => by
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbb j) (hM i j)) (h.v0 j).le).trans (h.le i)⟩

variable {d : V → V → ℝ} {R lo up bm K C η : ℝ} {M : Matrix V V ℝ} {b b' v : V → ℝ}

/-- **The class of the potential.** -/
theorem pot_cls (hd : Met d) (hR : 0 < R) (h : Con (M * Matrix.diagonal b) v η) (hη : η ≤ 1 / 2) (hlo : 0 < lo)
    (h1 : ∀ i, lo ≤ v i) (h2 : ∀ i, v i ≤ up) (hv : lo ≤ up) (hM : Mᵀ = M) (hM0 : ∀ i j, 0 ≤ M i j) (hb : ∀ i, 0 ≤ b i)
    (hbm : ∀ i, b i ≤ bm) (hbm0 : 0 ≤ bm) (hK : ∀ i, ∑ j, M i j ≤ K) (hK1 : 1 ≤ K) (p : ℕ) (hC : 2 ^ (p + 1) ≤ C) :
    Cls (rhoW d R (p + 1)) (wsum (rhoW d R (p + 1)) M + Fintype.card V) (2 * C * lamC (up / lo) η K bm (p + 1) * K) (pot M b) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have r0 : ∀ i j, 0 ≤ rhoW d R (p + 1) i j := fun i j =>
    add_nonneg zero_le_one (pow_nonneg (div_nonneg (hd.nn i j) hR.le) _)
  have hW : 0 ≤ wsum (rhoW d R (p + 1)) M := wsum_nn r0 hM0
  have hD : 0 ≤ wsum (rhoW d R (p + 1)) M + Fintype.card V := add_nonneg hW (Nat.cast_nonneg _)
  have hw : WOk (rhoW d R (p + 1)) (wsum (rhoW d R (p + 1)) M + Fintype.card V) C := rhoW_ok hd hR (Nat.succ_pos p) hC hD
  have c1 := boxM_cls (B := (univ : Finset V)) hd hR h hη hlo h1 h2 hM hM0 hb hbm hbm0 hK hK0 hv p
    (D := wsum (rhoW d R (p + 1)) M + Fintype.card V) (by rw [card_univ]; unfold wsum; linarith)
  have e : boxM (univ : Finset V) (res (M * Matrix.diagonal b)) = res (M * Matrix.diagonal b) := by
    ext i j; unfold boxM; simp
  rw [e] at c1
  have hs : ∀ i j, M i j = M j i := fun i j => congrFun (congrFun hM j) i
  have c2 : Cls (rhoW d R (p + 1)) (wsum (rhoW d R (p + 1)) M + Fintype.card V) K M :=
    ⟨hK0, hM0, hK, fun j => by simp_rw [hs _ j]; exact hK j, by
      change wsum (rhoW d R (p + 1)) M ≤ _
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]⟩
  exact c1.mul hw c2

/-- The constant of the error at the start of a group. -/
def endErr (C ν η K bm : ℝ) (q : ℕ) : ℝ := 24 * C ^ 4 * lamC ν η K bm q ^ 2 * K ^ 2 * bm

/-- **A slightly larger diagonal.** -/
theorem pot_inflate {Q : CutSys V E} (hd : Met d) (hR : 0 < R) (h : Con (M * Matrix.diagonal b') v η) (hη : η ≤ 1 / 2) (hlo : 0 < lo)
    (h1 : ∀ i, lo ≤ v i) (h2 : ∀ i, v i ≤ up) (hv : lo ≤ up) (hM : Mᵀ = M) (hM0 : ∀ i j, 0 ≤ M i j) (hb : ∀ i, 0 ≤ b i)
    (hbb : ∀ i, b i ≤ b' i) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hbζ : ∀ i, b' i ≤ (1 + ζ) ^ 2 * b i)
    (hbm : ∀ i, b' i ≤ bm) (hbm0 : 0 ≤ bm) (hK : ∀ i, ∑ j, M i j ≤ K) (hK1 : 1 ≤ K) (p : ℕ) (hC : 2 ^ (p + 1) ≤ C)
    (hQ : Q.Ok (rhoW d R (p + 1)) C) :
    wsum Q.tot (pot M b') ≤ C * wsum (rhoW d R (p + 1)) (pot M b) +
      endErr C (up / lo) η K bm (p + 1) * ζ * (wsum (rhoW d R (p + 1)) M + Fintype.card V) := by
  have h' := h.diag_le hM0 hb hbb
  have hC0 : 0 ≤ C := le_trans (by positivity) hC
  have r0 : ∀ i j, 0 ≤ rhoW d R (p + 1) i j := fun i j =>
    add_nonneg zero_le_one (pow_nonneg (div_nonneg (hd.nn i j) hR.le) _)
  have hD : 0 ≤ wsum (rhoW d R (p + 1)) M + Fintype.card V := add_nonneg (wsum_nn r0 hM0) (Nat.cast_nonneg _)
  have hw : WOk (rhoW d R (p + 1)) (wsum (rhoW d R (p + 1)) M + Fintype.card V) C := rhoW_ok hd hR (Nat.succ_pos p) hC hD
  have c' := pot_cls hd hR h hη hlo h1 h2 hv hM hM0 (fun i => (hb i).trans (hbb i)) hbm hbm0 hK hK1 p hC
  have c := pot_cls hd hR h' hη hlo h1 h2 hv hM hM0 hb (fun i => (hbb i).trans (hbm i)) hbm0 hK hK1 p hC
  have hδ : ∀ i, |b' i - b i| ≤ 3 * ζ * bm := fun i => by
    rw [abs_of_nonneg (sub_nonneg.2 (hbb i))]
    have a1 : ζ * b i ≤ ζ * bm := mul_le_mul_of_nonneg_left ((hbb i).trans (hbm i)) hζ0
    have a2 : ζ * (ζ * b i) ≤ 1 * (ζ * b i) := mul_le_mul_of_nonneg_right hζ1 (mul_nonneg hζ0 (hb i))
    have a3 := hbζ i
    nlinarith
  obtain ⟨X, hX, hle⟩ := pot_diag_cls hw h'.unit h.unit c c' hδ (by positivity)
  have t1 := tot_change hQ hC0 hX hle
  have t2 : wsum Q.tot (pot M b) ≤ C * wsum (rhoW d R (p + 1)) (pot M b) := by
    unfold wsum
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hQ.up i j) (h'.pot_nn hM0 i j)
  refine t1.trans (add_le_add t2 (le_of_eq ?_))
  unfold endErr
  ring

end Abstract

section State

variable {L : ℕ} [NeZero L] {E : Type*} [Fintype E]

lemma kerSt_nn {st : GlobalStageState L} (ht : 0 ≤ st.t) (i j : Torus3D L) : 0 ≤ kerSt st i j := by
  unfold kerSt; split_ifs
  · exact mul_nonneg ht (sq_nonneg _)
  · exact le_rfl

lemma kerSt_symm (hL : 3 ≤ L) (st : GlobalStageState L) : (kerSt st)ᵀ = kerSt st := by
  ext i j
  rw [Matrix.transpose_apply]
  unfold kerSt
  rw [fullRes_symm hL st j i]
  simp only [and_comm]

/-- The diagonal at the boundary of a stage: `av² (1 - α)` on the active sites, zero elsewhere. -/
def endB (st : GlobalStageState L) (av : Torus3D L → ℝ) (α : ℝ) (i : Torus3D L) : ℝ :=
  if i ∈ st.activeSet then av i ^ 2 * (1 - α) else 0

/-- **The end of a group.** For `α = 1` the diagonal is zero. -/
theorem end_mom (st : GlobalStageState L) (ht : 0 ≤ st.t) (av : Torus3D L → ℝ) {Q : CutSys (Torus3D L) E} {R C₁ : ℝ} {p : ℕ}
    (hl : ∀ a b, rhoT L R p a b ≤ C₁ * Q.tot a b) : momSt st R p ≤ C₁ * wsum Q.tot (pot (kerSt st) (endB st av 1)) := by
  have e : endB st av 1 = fun _ => 0 := by
    funext i; unfold endB; rw [sub_self, mul_zero, ite_self]
  rw [e, pot_zero]
  unfold momSt wsum
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hl i j) (kerSt_nn ht i j)

/-- **The start of a group.** -/
theorem start_fwd (hL : 3 ≤ L) (st : GlobalStageState L) (ht : 0 ≤ st.t) {av v : Torus3D L → ℝ} {Q : CutSys (Torus3D L) E}
    {α ζ η lo up bm K R C₁ : ℝ} {p : ℕ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hav : ∀ i ∈ st.activeSet, ‖st.siteA i‖ ≤ av i ∧ av i ≤ (1 + ζ) * ‖st.siteA i‖)
    (hcon : Con (kerSt st * Matrix.diagonal (endB st av α)) v η) (hη : η ≤ 1 / 2) (hlo : 0 < lo) (h1 : ∀ i, lo ≤ v i)
    (h2 : ∀ i, v i ≤ up) (hbm : ∀ i ∈ st.activeSet, av i ^ 2 * (1 - α) ≤ bm) (hbm0 : 0 ≤ bm)
    (hK : ∀ i, ∑ j, kerSt st i j ≤ K) (hK1 : 1 ≤ K) (hR : 0 < R) (hC : 2 ^ (p + 1) ≤ C₁) (hQ : Q.Ok (rhoT L R (p + 1)) C₁) :
    α * wsum Q.tot (pot (kerSt st) (endB st av α)) ≤
      C₁ * fwdSt st α R (p + 1) + endErr C₁ (up / lo) η K bm (p + 1) * ζ * (momSt st R (p + 1) + (L : ℝ) ^ 3) := by
  have hq : 0 ≤ 1 - α := sub_nonneg.2 hα1
  have hM0 := kerSt_nn ht
  -- the diagonal of the chain, restricted to the active sites
  set b₀ : Torus3D L → ℝ := endB st (fun i => ‖st.siteA i‖) α with hb₀
  have e0 : pot (kerSt st) (fun x => (1 - α) * ‖st.siteA x‖ ^ 2) = pot (kerSt st) b₀ := pot_congr fun j => by
    by_cases hj : j ∈ st.activeSet
    · left; rw [hb₀]; unfold endB; rw [ite_eq_left hj, mul_comm]
    · right; intro i; unfold kerSt; exact ite_eq_right fun h => hj h.2
  have hsq : ∀ i, 0 ≤ b₀ i ∧ b₀ i ≤ endB st av α i ∧ endB st av α i ≤ (1 + ζ) ^ 2 * b₀ i ∧ endB st av α i ≤ bm := fun i => by
    rw [hb₀]; unfold endB
    by_cases hi : i ∈ st.activeSet
    · simp only [ite_eq_left hi]
      obtain ⟨a1, a2⟩ := hav i hi
      have a0 := norm_nonneg (st.siteA i)
      refine ⟨mul_nonneg (sq_nonneg _) hq, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a0 a1 2) hq, ?_, hbm i hi⟩
      calc _ ≤ ((1 + ζ) * ‖st.siteA i‖) ^ 2 * (1 - α) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (a0.trans a1) a2 2) hq
        _ = _ := by ring
    · simp only [ite_eq_right hi, mul_zero, le_refl, true_and]; exact hbm0
  have i0 : Torus3D L := 0
  have key := pot_inflate (d := dT L) (Q := Q) dT_met hR hcon hη hlo h1 h2 ((h1 i0).trans (h2 i0)) (kerSt_symm hL st) hM0
    (fun i => (hsq i).1) (fun i => (hsq i).2.1) hζ0 hζ1 (fun i => (hsq i).2.2.1) (fun i => (hsq i).2.2.2) hbm0 hK hK1 p hC hQ
  have hcard : (Fintype.card (Torus3D L) : ℝ) = (L : ℝ) ^ 3 := by simp [Torus3D, ZMod.card]
  have hC0 : 0 ≤ C₁ := le_trans (by positivity) hC
  have hm : 0 ≤ momSt st R (p + 1) := wsum_nn (fun i j =>
    add_nonneg zero_le_one (pow_nonneg (div_nonneg (dT_met.nn i j) hR.le) _)) hM0
  have herr : 0 ≤ endErr C₁ (up / lo) η K bm (p + 1) * ζ * (momSt st R (p + 1) + (L : ℝ) ^ 3) := by
    unfold endErr; positivity
  rw [hcard] at key
  have h3 := mul_le_mul_of_nonneg_left key hα0
  have h4 : fwdSt st α R (p + 1) = α * wsum (rhoW (dT L) R (p + 1)) (pot (kerSt st) b₀) := by
    unfold fwdSt; rw [e0]; rfl
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_right hα1 herr
  change α * _ ≤ α * (_ + endErr C₁ (up / lo) η K bm (p + 1) * ζ * (momSt st R (p + 1) + (L : ℝ) ^ 3)) at h3
  linarith

end State

end

end Anderson3D.Msd
