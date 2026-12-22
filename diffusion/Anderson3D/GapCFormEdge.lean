import Anderson3D.GapCFormCube

/-!
# Part C: all edges against the split energy

`form_le`: a symmetric edge weight `m` on the torus, applied to `α + v`, is bounded by the split
energy `∑ |α|² + b⁻¹ ‖∇v‖²`. Edges of length `≤ R` use `short_edges_le`; longer ones use exponential
decay and the translation estimate `∑_x |v(x+z) - v(x)|² ≤ |z|² ‖∇v‖²`.
-/

namespace Anderson3D.GapCForm

open Anderson3D Anderson3D.SweepCommit Anderson3D.StageTrans
open AndersonTools TrialUpdates

noncomputable section

variable {L : ℕ} [NeZero L]

lemma gradNormSq_nonneg (v : Torus3D L → ℂ) : 0 ≤ torusGradNormSq L v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `ℓ²` norm of the difference of `v` and its translate. -/
def shiftNorm (v : Torus3D L → ℂ) (z : Torus3D L) : ℝ := Traces.vecNorm fun x => v (x + z) - v x

lemma shiftNorm_translate (v : Torus3D L → ℂ) (z c : Torus3D L) :
    Traces.vecNorm (fun x => v (x + c + z) - v (x + c)) = shiftNorm v z := by
  unfold shiftNorm Traces.vecNorm Traces.vecNormSq
  rw [sum_translate (fun x => ‖v (x + z) - v x‖ ^ 2) c]

lemma shiftNorm_add (v : Torus3D L → ℂ) (a b : Torus3D L) :
    shiftNorm v (a + b) ≤ shiftNorm v a + shiftNorm v b := by
  have h := Traces.vecNorm_add_le (fun x => v (x + a + b) - v (x + a)) (fun x => v (x + a) - v x)
  rw [shiftNorm_translate] at h
  have he : (fun x => v (x + a + b) - v (x + a)) + (fun x => v (x + a) - v x) =
      fun x => v (x + (a + b)) - v x := by
    funext x; simp only [Pi.add_apply, ← add_assoc]; ring
  rw [he] at h
  unfold shiftNorm at h ⊢; linarith

lemma shiftNorm_neg (v : Torus3D L → ℂ) (a : Torus3D L) : shiftNorm v (-a) = shiftNorm v a := by
  rw [← shiftNorm_translate v (-a) a]
  unfold shiftNorm Traces.vecNorm Traces.vecNormSq
  congr 1; refine Finset.sum_congr rfl fun x _ => ?_
  simp only [add_neg_cancel_right]
  rw [norm_sub_rev]

lemma shiftNorm_nsmul (v : Torus3D L → ℂ) (a : Torus3D L) (n : ℕ) :
    shiftNorm v (n • a) ≤ n * shiftNorm v a := by
  induction n with
  | zero => simp [shiftNorm, Traces.vecNorm, Traces.vecNormSq]
  | succ n ih =>
    rw [succ_nsmul]; refine (shiftNorm_add v _ _).trans ?_
    push_cast; linarith

lemma shiftNorm_basis (v : Torus3D L → ℂ) (d : Fin 3) :
    shiftNorm v (torusBasis L d) ≤ Real.sqrt (torusGradNormSq L v) :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ =>
    Finset.single_le_sum (f := fun j : Fin 3 => ‖v (x + torusBasis L j) - v x‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ d))

lemma l1Dist_translate (x z : Torus3D L) :
    ResetGeom.torusL1Dist L x (x + z) = ResetGeom.torusL1Dist L 0 z := by
  unfold ResetGeom.torusL1Dist ResetGeom.zmodDist
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.zero_apply]
  congr 2 <;> ring

/-- `‖v(· + z) - v‖₂ ≤ |z|₁ ‖∇v‖₂`. -/
lemma shiftNorm_le (v : Torus3D L → ℂ) (z : Torus3D L) :
    shiftNorm v z ≤ (ResetGeom.torusL1Dist L 0 z : ℝ) * Real.sqrt (torusGradNormSq L v) := by
  set S := Real.sqrt (torusGradNormSq L v)
  have hcoord : ∀ d : Fin 3, shiftNorm v (z d • torusBasis L d) ≤
      (ResetGeom.zmodDist (0 : ZMod L) (z d) : ℝ) * S := fun d => by
    have hb := shiftNorm_basis v d
    unfold ResetGeom.zmodDist
    rcases le_total (0 - z d).val (z d - 0).val with h | h
    · rw [min_eq_left h]
      have he : z d • torusBasis L d = -((0 - z d).val • torusBasis L d) := by
        rw [← Nat.cast_smul_eq_nsmul (ZMod L), ZMod.natCast_zmod_val, zero_sub, neg_smul, neg_neg]
      rw [he, shiftNorm_neg]
      exact (shiftNorm_nsmul v _ _).trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
    · rw [min_eq_right h]
      have he : z d • torusBasis L d = (z d - 0).val • torusBasis L d := by
        rw [← Nat.cast_smul_eq_nsmul (ZMod L), ZMod.natCast_zmod_val, sub_zero]
      rw [he]
      exact (shiftNorm_nsmul v _ _).trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  have hz : z = z 0 • torusBasis L 0 + z 1 • torusBasis L 1 + z 2 • torusBasis L 2 := by
    funext j; fin_cases j <;> simp [torusBasis]
  have h1 := shiftNorm_add v (z 0 • torusBasis L 0 + z 1 • torusBasis L 1) (z 2 • torusBasis L 2)
  have h2 := shiftNorm_add v (z 0 • torusBasis L 0) (z 1 • torusBasis L 1)
  rw [← hz] at h1
  have h3 : (ResetGeom.torusL1Dist L 0 z : ℝ) = ResetGeom.zmodDist (0 : ZMod L) (z 0) +
      ResetGeom.zmodDist (0 : ZMod L) (z 1) + ResetGeom.zmodDist (0 : ZMod L) (z 2) := by
    unfold ResetGeom.torusL1Dist; rw [Fin.sum_univ_three]; push_cast; rfl
  rw [h3]
  linarith [hcoord 0, hcoord 1, hcoord 2]

/-- Constant of the long edges. -/
def farT (c : ℝ) (R : ℕ) : ℝ :=
  8 / c ^ 2 * ((1 + 12 / (c / 2)) ^ 3 / (1 - Real.exp (-(c / 2 / 2))) * Real.exp (-((c / 2 / 2) * (R : ℝ))))

lemma farT_nonneg {c : ℝ} (hc : 0 < c) (R : ℕ) : 0 ≤ farT c R := by
  have : Real.exp (-(c / 2 / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1 : 0 < 1 - Real.exp (-(c / 2 / 2)) := by linarith
  unfold farT; positivity

/-- **Long edges**. -/
theorem long_edges_le {c : ℝ} (hc : 0 < c) (R : ℕ) (v : Torus3D L → ℂ) :
    ∑ x, ∑ y, (if R < ResetGeom.torusL1Dist L x y then
      Real.exp (-(c * (ResetGeom.torusL1Dist L x y : ℝ))) else 0) * ‖v x - v y‖ ^ 2 ≤
      farT c R * torusGradNormSq L v := by
  let k : ℕ → ℝ := fun n => if R < n then Real.exp (-(c * (n : ℝ))) else 0
  have hk : ∀ n, 0 ≤ k n := fun n => by simp only [k]; split_ifs <;> positivity
  have h1 : ∑ x, ∑ y, k (ResetGeom.torusL1Dist L x y) * ‖v x - v y‖ ^ 2 =
      ∑ z, k (ResetGeom.torusL1Dist L 0 z) * (shiftNorm v z) ^ 2 := by
    have h2 : ∀ x, ∑ y, k (ResetGeom.torusL1Dist L x y) * ‖v x - v y‖ ^ 2 =
        ∑ z, k (ResetGeom.torusL1Dist L 0 z) * ‖v (x + z) - v x‖ ^ 2 := fun x => by
      refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun z => ?_).symm
      change _ = k (ResetGeom.torusL1Dist L x (x + z)) * ‖v x - v (x + z)‖ ^ 2
      rw [l1Dist_translate, norm_sub_rev]
    rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.mul_sum]; congr 1
    exact (Traces.vecNorm_sq _).symm
  change ∑ x, ∑ y, k (ResetGeom.torusL1Dist L x y) * ‖v x - v y‖ ^ 2 ≤ _
  rw [h1]
  have hG := gradNormSq_nonneg v
  have h3 : ∀ z, k (ResetGeom.torusL1Dist L 0 z) * (shiftNorm v z) ^ 2 ≤
      (if R ≤ ResetGeom.torusL1Dist L 0 z then
        Real.exp (-(c / 2 * (ResetGeom.torusL1Dist L 0 z : ℝ))) else 0) *
        (8 / c ^ 2 * torusGradNormSq L v) := fun z => by
    set n := ResetGeom.torusL1Dist L 0 z
    by_cases hn : R < n
    · simp only [k, hn, hn.le, ↓reduceIte]
      have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (shiftNorm_le v z) 2
      rw [mul_pow, Real.sq_sqrt hG] at h4
      have h5 : (n : ℝ) ^ 2 * Real.exp (-(c * (n : ℝ))) ≤
          8 / c ^ 2 * Real.exp (-(c / 2 * (n : ℝ))) := by
        have h6 := Real.quadratic_le_exp_of_nonneg (x := c / 2 * (n : ℝ)) (by positivity)
        have h7 : (n : ℝ) ^ 2 ≤ 8 / c ^ 2 * Real.exp (c / 2 * (n : ℝ)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          have : 0 ≤ c / 2 * (n : ℝ) := by positivity
          nlinarith
        calc _ ≤ (8 / c ^ 2 * Real.exp (c / 2 * (n : ℝ))) * Real.exp (-(c * (n : ℝ))) :=
              mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
          _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      calc _ ≤ Real.exp (-(c * (n : ℝ))) * ((n : ℝ) ^ 2 * torusGradNormSq L v) :=
            mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
        _ = ((n : ℝ) ^ 2 * Real.exp (-(c * (n : ℝ)))) * torusGradNormSq L v := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h5 hG
        _ = _ := by ring
    · simp only [k, hn, ↓reduceIte, zero_mul]
      split_ifs <;> positivity
  refine (Finset.sum_le_sum fun z _ => h3 z).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_filter]
  have h8 := ResetGeom.tail_sum_exp_neg_torusL1Dist_le (L := L) 0 (half_pos hc) R
  calc _ ≤ _ := mul_le_mul_of_nonneg_right h8 (by positivity)
    _ = _ := by unfold farT; ring

/-- Constant of the lattice part of `form_le`. -/
def edgeC (M N K c : ℝ) (R : ℕ) : ℝ :=
  2808000 * (M ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ)) + K * farT c R

lemma edgeC_nonneg {M N K c : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hK : 0 ≤ K) (hc : 0 < c) (R : ℕ) :
    0 ≤ edgeC M N K c R :=
  add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg hM _) (Real.rpow_nonneg hN _)))
    (mul_nonneg hK (farT_nonneg hc R))

/-- All edges, lattice part. -/
theorem edges_le {R : ℕ} (hR : 1 ≤ R) (hL : 6 * R < L) (m : Torus3D L → Torus3D L → ℝ)
    (hm : ∀ x y, 0 ≤ m x y) (hsym : ∀ x y, m x y = m y x) {M N K c : ℝ} (hM0 : 0 ≤ M) (hN0 : 0 ≤ N)
    (hK0 : 0 ≤ K) (hc : 0 < c) (hM : ∀ x, ∑ y, m x y ≤ M)
    (hN : ∀ x₀ : Torus3D L, ∑ u ∈ innerCube R, ∑ u' ∈ innerCube R,
      m (embedCube6 L R x₀ u) (embedCube6 L R x₀ u') ≤ N)
    (hfar : ∀ x y, R < ResetGeom.torusL1Dist L x y →
      m x y ≤ K * Real.exp (-(c * (ResetGeom.torusL1Dist L x y : ℝ)))) (v : Torus3D L → ℂ) :
    ∑ x, ∑ y, m x y * ‖v x - v y‖ ^ 2 ≤ edgeC M N K c R * torusGradNormSq L v := by
  let ms : Torus3D L → Torus3D L → ℝ := fun x y => if ResetGeom.torusL1Dist L x y ≤ R then m x y else 0
  have hms0 : ∀ x y, 0 ≤ ms x y := fun x y => by simp only [ms]; split_ifs; exacts [hm x y, le_rfl]
  have hmsm : ∀ x y, ms x y ≤ m x y := fun x y => by
    simp only [ms]; split_ifs; exacts [le_rfl, hm x y]
  have h1 := short_edges_le hR hL ms hms0
    (fun x y => by simp only [ms]; rw [ResetGeom.torusL1Dist_comm L x y, hsym x y])
    (fun x y h => by by_contra hc; exact h (by simp only [ms, hc, ↓reduceIte]))
    hM0 hN0 (fun x => (Finset.sum_le_sum fun y _ => hmsm x y).trans (hM x))
    (fun x₀ => (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun u' _ => hmsm _ _).trans (hN x₀)) v
  have h2 := mul_le_mul_of_nonneg_left (long_edges_le (L := L) hc R v) hK0
  rw [Finset.mul_sum] at h2
  have h3 : ∑ x, ∑ y, m x y * ‖v x - v y‖ ^ 2 ≤ ∑ x, ∑ y, ms x y * ‖v x - v y‖ ^ 2 +
      ∑ x, K * ∑ y, (if R < ResetGeom.torusL1Dist L x y then
        Real.exp (-(c * (ResetGeom.torusL1Dist L x y : ℝ))) else 0) * ‖v x - v y‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases h : ResetGeom.torusL1Dist L x y ≤ R
    · simp only [ms, h, not_lt.mpr h, ↓reduceIte, mul_zero, add_zero, le_refl]
    · simp only [ms, h, not_le.mp h, ↓reduceIte, zero_add]
      exact hfar x y (not_le.mp h)
  unfold edgeC; rw [add_mul, mul_assoc K]; linarith

/-- **Edge energy of `α + v` against the split energy**: `M_α` bounds
the rows of the sites that carry `α`. -/
theorem form_le {R : ℕ} (hR : 1 ≤ R) (hL : 6 * R < L) (m : Torus3D L → Torus3D L → ℝ)
    (hm : ∀ x y, 0 ≤ m x y) (hsym : ∀ x y, m x y = m y x) {M N K c M_α b : ℝ} (hM0 : 0 ≤ M)
    (hN0 : 0 ≤ N) (hK0 : 0 ≤ K) (hc : 0 < c) (hMα0 : 0 ≤ M_α) (hb : 0 < b) (hM : ∀ x, ∑ y, m x y ≤ M)
    (hN : ∀ x₀ : Torus3D L, ∑ u ∈ innerCube R, ∑ u' ∈ innerCube R,
      m (embedCube6 L R x₀ u) (embedCube6 L R x₀ u') ≤ N)
    (hfar : ∀ x y, R < ResetGeom.torusL1Dist L x y →
      m x y ≤ K * Real.exp (-(c * (ResetGeom.torusL1Dist L x y : ℝ))))
    (α v : Torus3D L → ℂ) (hα : ∀ x, α x ≠ 0 → ∑ y, m x y ≤ M_α) :
    (1 / 2) * ∑ x, ∑ y, m x y * ‖(α x + v x) - (α y + v y)‖ ^ 2 ≤
      (3 * M_α + 3 / 2 * b * edgeC M N K c R) *
        ((∑ x, ‖α x‖ ^ 2) + b⁻¹ * torusGradNormSq L v) := by
  have h1 := edges_le hR hL m hm hsym hM0 hN0 hK0 hc hM hN hfar v
  have hsq : ∀ x y, ‖(α x + v x) - (α y + v y)‖ ^ 2 ≤
      3 * ‖α x‖ ^ 2 + 3 * ‖α y‖ ^ 2 + 3 * ‖v x - v y‖ ^ 2 := fun x y => by
    have h2 : ‖(α x + v x) - (α y + v y)‖ ≤ ‖α x‖ + ‖α y‖ + ‖v x - v y‖ := by
      rw [show (α x + v x) - (α y + v y) = (α x - α y) + (v x - v y) by ring]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖α x‖ - ‖α y‖), sq_nonneg (‖α x‖ - ‖v x - v y‖),
      sq_nonneg (‖α y‖ - ‖v x - v y‖)]
  have hrow : ∑ x, ∑ y, m x y * ‖α x‖ ^ 2 ≤ M_α * ∑ x, ‖α x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul]
    by_cases hx : α x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_right (hα x hx) (sq_nonneg _)
  have hcol : ∑ x, ∑ y, m x y * ‖α y‖ ^ 2 = ∑ x, ∑ y, m x y * ‖α x‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hsym]
  have h4 : ∑ x, ∑ y, m x y * ‖(α x + v x) - (α y + v y)‖ ^ 2 ≤
      3 * ∑ x, ∑ y, m x y * ‖α x‖ ^ 2 + 3 * ∑ x, ∑ y, m x y * ‖α y‖ ^ 2 +
        3 * ∑ x, ∑ y, m x y * ‖v x - v y‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (hsq x y) (hm x y); linarith
  have hG := gradNormSq_nonneg v
  have hE := edgeC_nonneg hM0 hN0 hK0 hc R
  have hS : 0 ≤ ∑ x, ‖α x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h5 : (3 * M_α + 3 / 2 * b * edgeC M N K c R) * ((∑ x, ‖α x‖ ^ 2) + b⁻¹ * torusGradNormSq L v) =
      3 * M_α * (∑ x, ‖α x‖ ^ 2) + 3 / 2 * (edgeC M N K c R * torusGradNormSq L v) +
        (3 * M_α * (b⁻¹ * torusGradNormSq L v) + 3 / 2 * b * edgeC M N K c R * ∑ x, ‖α x‖ ^ 2) := by
    field_simp; ring
  have h6 : 0 ≤ 3 * M_α * (b⁻¹ * torusGradNormSq L v) + 3 / 2 * b * edgeC M N K c R * ∑ x, ‖α x‖ ^ 2 := by
    positivity
  rw [h5]; rw [hcol] at h4; linarith

end

end Anderson3D.GapCForm
