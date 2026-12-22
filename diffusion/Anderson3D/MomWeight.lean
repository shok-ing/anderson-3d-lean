import Anderson3D.MsdGroup
import Anderson3D.MsdStage

/-!
# Coordinate functions for the weight

Moment proof, step 3. The real and imaginary parts of `(L / 2 π) exp (2 π i x_b / L)`, shifted to be nonnegative.

* `cfn_nn`, `cfn_le`: nonnegative, differences at most `L`.
* `cfn_dist`: a difference is at most the distance; `cfn_stp`: at most `1` along an edge.
* **`dT_pow_le`**: `dT ^ p ≤ 9 ^ p ∑ |cfn y - cfn x| ^ p`, the sum over the six functions.
-/

namespace Anderson3D.Msd

open Finset
open scoped BigOperators

noncomputable section

set_option linter.unusedSectionVars false

variable {L : ℕ} [NeZero L]

/-- The angle of a residue. -/
def zang (x : ZMod L) : ℝ := 2 * Real.pi * x.val / L

/-- The two functions on a cycle. -/
def zfn (e : Bool) (x : ZMod L) : ℝ := L / (2 * Real.pi) * (1 + if e then Real.cos (zang x) else Real.sin (zang x))

lemma L_pos' : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))

lemma zang_add (x y : ZMod L) : ∃ n : ℕ, zang x + zang y = zang (x + y) + n * (2 * Real.pi) := by
  refine ⟨(x.val + y.val) / L, ?_⟩
  have h := Nat.div_add_mod (x.val + y.val) L
  have h' : (L : ℝ) * ((x.val + y.val) / L : ℕ) + ((x.val + y.val) % L : ℕ) = x.val + y.val := by exact_mod_cast h
  have hL := (L_pos' (L := L)).ne'
  unfold zang
  rw [ZMod.val_add]
  field_simp
  linarith

lemma cos_zang_add (x y : ZMod L) : Real.cos (zang (x + y)) = Real.cos (zang x + zang y) := by
  obtain ⟨n, h⟩ := zang_add x y
  rw [h, Real.cos_add_nat_mul_two_pi]

lemma sin_zang_add (x y : ZMod L) : Real.sin (zang (x + y)) = Real.sin (zang x + zang y) := by
  obtain ⟨n, h⟩ := zang_add x y
  rw [h, Real.sin_add_nat_mul_two_pi]

lemma zang_nn (x : ZMod L) : 0 ≤ zang x := by unfold zang; positivity

lemma zfn_val (e : Bool) (x w : ZMod L) : |zfn e (x + w) - zfn e x| ≤ w.val := by
  have hL := L_pos' (L := L)
  have h1 : |(if e then Real.cos (zang (x + w)) else Real.sin (zang (x + w))) -
      (if e then Real.cos (zang x) else Real.sin (zang x))| ≤ zang w := by
    cases e
    · rw [ite_eq_right (by simp), ite_eq_right (by simp), sin_zang_add]
      refine (Real.abs_sin_sub_sin_le _ _).trans (le_of_eq ?_)
      rw [add_sub_cancel_left, abs_of_nonneg (zang_nn w)]
    · rw [ite_eq_left rfl, ite_eq_left rfl, cos_zang_add]
      refine (Real.abs_cos_sub_cos_le _ _).trans (le_of_eq ?_)
      rw [add_sub_cancel_left, abs_of_nonneg (zang_nn w)]
  have h2 : zfn e (x + w) - zfn e x = L / (2 * Real.pi) * ((if e then Real.cos (zang (x + w)) else Real.sin (zang (x + w))) -
      (if e then Real.cos (zang x) else Real.sin (zang x))) := by unfold zfn; ring
  have h3 : (0 : ℝ) ≤ L / (2 * Real.pi) := by positivity
  rw [h2, abs_mul, abs_of_nonneg h3]
  refine (mul_le_mul_of_nonneg_left h1 h3).trans (le_of_eq ?_)
  unfold zang; field_simp

lemma zfn_dist (e : Bool) (x y : ZMod L) : |zfn e y - zfn e x| ≤ ResetGeom.zmodDist x y := by
  unfold ResetGeom.zmodDist
  rw [Nat.cast_min]
  refine le_min ?_ ?_
  · have h := zfn_val e y (x - y)
    rwa [add_sub_cancel, abs_sub_comm] at h
  · have h := zfn_val e x (y - x)
    rwa [add_sub_cancel] at h

/-- The chord controls the arc. -/
lemma zmodDist_sq_le (x y : ZMod L) :
    (ResetGeom.zmodDist x y : ℝ) ^ 2 ≤ 4 * (|zfn true y - zfn true x| ^ 2 + |zfn false y - zfn false x| ^ 2) := by
  have hL := L_pos' (L := L)
  have hpi := Real.pi_pos
  set w := y - x with hw
  have hy : y = x + w := by rw [hw]; abel
  have e1 : |zfn true y - zfn true x| ^ 2 + |zfn false y - zfn false x| ^ 2 =
      (L / (2 * Real.pi)) ^ 2 * (2 - 2 * Real.cos (zang w)) := by
    rw [sq_abs, sq_abs, hy]
    unfold zfn
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by simp), ite_eq_right (by simp), cos_zang_add, sin_zang_add, Real.cos_add, Real.sin_add]
    have a1 := Real.sin_sq_add_cos_sq (zang x)
    have a2 := Real.sin_sq_add_cos_sq (zang w)
    have : (Real.cos (zang x) * Real.cos (zang w) - Real.sin (zang x) * Real.sin (zang w) - Real.cos (zang x)) ^ 2 +
        (Real.sin (zang x) * Real.cos (zang w) + Real.cos (zang x) * Real.sin (zang w) - Real.sin (zang x)) ^ 2 =
        2 - 2 * Real.cos (zang w) := by
      linear_combination (Real.cos (zang w) ^ 2 + Real.sin (zang w) ^ 2 - 2 * Real.cos (zang w) + 1) * a1 + a2
    linear_combination (L / (2 * Real.pi)) ^ 2 * this
  have e2 : Real.cos (zang w) = 1 - 2 * Real.sin (zang w / 2) ^ 2 := by
    have := Real.cos_two_mul (zang w / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at this
    have h := Real.sin_sq_add_cos_sq (zang w / 2)
    linarith
  set δ : ℝ := (ResetGeom.zmodDist x y : ℝ) with hδ
  have hδ0 : 0 ≤ δ := Nat.cast_nonneg _
  have hs : 2 / Real.pi * (Real.pi * δ / L) ≤ Real.sin (zang w / 2) := by
    by_cases h0 : w = 0
    · have : δ = 0 := by
        rw [hδ]; unfold ResetGeom.zmodDist
        rw [← hw, h0, ZMod.val_zero]; simp
      rw [this, h0]; unfold zang; simp
    · have hneg : (x - y).val = L - w.val := by
        rw [show x - y = -w by rw [hw]; abel, ZMod.neg_val, ite_eq_right h0]
      have hlt : w.val < L := ZMod.val_lt w
      have hd : δ = min ((L : ℝ) - w.val) w.val := by
        rw [hδ]; unfold ResetGeom.zmodDist
        rw [← hw, hneg, Nat.cast_min, Nat.cast_sub hlt.le]
      have hz : zang w / 2 = Real.pi * w.val / L := by unfold zang; ring
      rcases le_total ((L : ℝ) - w.val) w.val with h | h
      · rw [min_eq_left h] at hd
        have e3 : Real.sin (zang w / 2) = Real.sin (Real.pi * δ / L) := by
          rw [hz, hd, ← Real.sin_pi_sub]; congr 1; field_simp
        rw [e3]
        refine Real.mul_le_sin (by positivity) ?_
        rw [div_le_div_iff₀ hL two_pos]; nlinarith
      · rw [min_eq_right h] at hd
        rw [hz, hd]
        refine Real.mul_le_sin (by positivity) ?_
        rw [div_le_div_iff₀ hL two_pos]; nlinarith
  have hs' : 2 * δ / L ≤ Real.sin (zang w / 2) := by
    refine le_trans (le_of_eq ?_) hs
    field_simp
  have h4 := pow_le_pow_left₀ (by positivity) hs' 2
  rw [e1, e2]
  have h5 : (L / (2 * Real.pi)) ^ 2 * (2 - 2 * (1 - 2 * Real.sin (zang w / 2) ^ 2)) =
      (L / Real.pi) ^ 2 * Real.sin (zang w / 2) ^ 2 := by ring
  rw [h5]
  have h6 : (L / Real.pi) ^ 2 * (2 * δ / L) ^ 2 = 4 / Real.pi ^ 2 * δ ^ 2 := by field_simp; ring
  have h7 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (L / Real.pi))
  rw [h6] at h7
  have h8 : (1 : ℝ) / 4 ≤ 4 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [Real.pi_le_four]
  nlinarith [mul_le_mul_of_nonneg_right h8 (sq_nonneg δ)]

lemma zmodDist_pow_le (x y : ZMod L) (p : ℕ) :
    (ResetGeom.zmodDist x y : ℝ) ^ p ≤ 3 ^ p * (|zfn true y - zfn true x| ^ p + |zfn false y - zfn false x| ^ p) := by
  have h := zmodDist_sq_le x y
  have hd : (0 : ℝ) ≤ ResetGeom.zmodDist x y := Nat.cast_nonneg _
  set A := |zfn true y - zfn true x|
  set B := |zfn false y - zfn false x|
  have hA : 0 ≤ A := abs_nonneg _
  have hB : 0 ≤ B := abs_nonneg _
  have hA' := pow_nonneg hA p
  have hB' := pow_nonneg hB p
  rcases le_total A B with h1 | h1
  · have h2 : (ResetGeom.zmodDist x y : ℝ) ≤ 3 * B := (abs_le_of_sq_le_sq' (by nlinarith) (by positivity)).2
    refine (pow_le_pow_left₀ hd h2 p).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have h2 : (ResetGeom.zmodDist x y : ℝ) ≤ 3 * A := (abs_le_of_sq_le_sq' (by nlinarith) (by positivity)).2
    refine (pow_le_pow_left₀ hd h2 p).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The six coordinate functions. -/
def cfn (i : Fin 3 × Bool) (x : Torus3D L) : ℝ := zfn i.2 (x i.1)

lemma cfn_nn (i : Fin 3 × Bool) (x : Torus3D L) : 0 ≤ cfn i x := by
  unfold cfn zfn
  refine mul_nonneg (by have := Real.pi_pos; positivity) ?_
  split_ifs
  · linarith [Real.neg_one_le_cos (zang (x i.1))]
  · linarith [Real.neg_one_le_sin (zang (x i.1))]

lemma cfn_dist (i : Fin 3 × Bool) (x y : Torus3D L) : |cfn i y - cfn i x| ≤ dT L x y := by
  refine (zfn_dist i.2 (x i.1) (y i.1)).trans ?_
  unfold dT ResetGeom.torusL1Dist
  exact_mod_cast single_le_sum (f := fun j => ResetGeom.zmodDist (x j) (y j)) (fun _ _ => Nat.zero_le _) (mem_univ i.1)

lemma cfn_le (i : Fin 3 × Bool) (x y : Torus3D L) : |cfn i y - cfn i x| ≤ L := by
  refine (zfn_dist i.2 (x i.1) (y i.1)).trans ?_
  unfold ResetGeom.zmodDist
  exact_mod_cast (min_le_left _ _).trans (ZMod.val_lt _).le

lemma cfn_stp (i : Fin 3 × Bool) (d : Fin 3) (x : Torus3D L) : |cfn i (stp d x) - cfn i x| ≤ 1 := by
  unfold cfn stp
  have h := zfn_val i.2 (x i.1) (TrialUpdates.torusBasis L d i.1)
  rw [Pi.add_apply]
  refine h.trans ?_
  change ((if i.1 = d then (1 : ZMod L) else 0).val : ℝ) ≤ 1
  have h1 : (1 : ZMod L).val ≤ 1 := by
    rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_le _ _
  by_cases hd : i.1 = d
  · rw [ite_eq_left hd]; exact_mod_cast h1
  · rw [ite_eq_right hd, ZMod.val_zero, Nat.cast_zero]; exact zero_le_one

/-- **The distance is controlled by the six functions.** -/
theorem dT_pow_le (x y : Torus3D L) (p : ℕ) : dT L x y ^ p ≤ 9 ^ p * ∑ i : Fin 3 × Bool, |cfn i y - cfn i x| ^ p := by
  obtain ⟨b, -, hb⟩ := exists_max_image univ (fun j : Fin 3 => (ResetGeom.zmodDist (x j) (y j) : ℝ)) univ_nonempty
  have h1 : dT L x y ≤ 3 * ResetGeom.zmodDist (x b) (y b) := by
    unfold dT ResetGeom.torusL1Dist
    push_cast
    refine (sum_le_sum fun j _ => hb j (mem_univ j)).trans (le_of_eq ?_)
    simp
  have h0 : 0 ≤ dT L x y := Nat.cast_nonneg _
  refine (pow_le_pow_left₀ h0 h1 p).trans ?_
  rw [mul_pow, show (9 : ℝ) ^ p = 3 ^ p * 3 ^ p by rw [← mul_pow]; norm_num, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((zmodDist_pow_le (x b) (y b) p).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    (by positivity)
  rw [Fintype.sum_prod_type]
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun c : Fin 3 => ∑ e : Bool, |cfn (c, e) y - cfn (c, e) x| ^ p)
    (fun c _ => sum_nonneg fun e _ => by positivity) (mem_univ b))
  rw [Fintype.sum_bool]; rfl

end

end Anderson3D.Msd
