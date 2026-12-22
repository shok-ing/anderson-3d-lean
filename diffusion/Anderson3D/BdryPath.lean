import Anderson3D.DensProp

/-!
# Path expansion of a torus Green entry at certified sites

At a site `i` every path of `k` directed steps from which meets the active set `A`, the column recurrence of the
resolvent gives `R i y = Σ_p co k i p * R p y + so k y i`, where `co k i p` vanishes unless `p ∈ A` and `p - i` is a
sum of at most `k` directed steps. The coefficients read `A` only at the sites `i + w`, `w ∈ reach k`.

* **`path_two`** : for two certified sites `x, y`, `R x y` is a sum over pairs of active sites near `x` and `y`,
  plus a term which contains no resolvent entry.
-/

namespace Anderson3D.Bdry

open scoped BigOperators Matrix
open Anderson3D Anderson3D.TraceBridge Anderson3D.Operator Anderson3D.Dens
open AndersonTools AndersonTools.Traces

noncomputable section

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- Copy of the private `TraceBridge.torus_step_shift_sum`. -/
lemma step_shift_sum (φ : Torus3D L → ℂ) (i : Torus3D L) :
    ∑ k : Fin 6, φ (i + torusDirectedStep L 0 - torusStep L k) =
      φ i + (φ (i + torusDirectedStep L 1) + φ (i + torusDirectedStep L 2) +
        φ (i + torusDirectedStep L 3) + φ (i + torusDirectedStep L 4) +
        φ (i + torusDirectedStep L 5)) := by
  have hvec : ∀ (a b c : ZMod L) (x y z : ℤ) (p q r : ZMod L),
      a - (x : ZMod L) = p → b - (y : ZMod L) = q → c - (z : ZMod L) = r →
      i + ![a, b, c] - projTorus L ![x, y, z] = i + ![p, q, r] := by
    intro a b c x y z p q r h1 h2 h3
    funext j; fin_cases j
    · show i 0 + a - (x : ZMod L) = i 0 + p; rw [add_sub_assoc, h1]
    · show i 1 + b - (y : ZMod L) = i 1 + q; rw [add_sub_assoc, h2]
    · show i 2 + c - (z : ZMod L) = i 2 + r; rw [add_sub_assoc, h3]
  have h0 : i + torusDirectedStep L 0 - torusStep L 0 = i := by
    have h := hvec 1 0 0 1 0 0 0 0 0 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    have hz : i + (![0, 0, 0] : Fin 3 → ZMod L) = i := by
      funext j; fin_cases j <;> (show i _ + 0 = i _; exact add_zero _)
    exact h.trans hz
  have h1 : i + torusDirectedStep L 0 - torusStep L 1 = i + torusDirectedStep L 1 :=
    hvec 1 0 0 (-1) 0 0 2 0 0 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have h2 : i + torusDirectedStep L 0 - torusStep L 2 = i + torusDirectedStep L 3 :=
    hvec 1 0 0 0 1 0 1 (-1) 0 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have h3 : i + torusDirectedStep L 0 - torusStep L 3 = i + torusDirectedStep L 2 :=
    hvec 1 0 0 0 (-1) 0 1 1 0 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have h4 : i + torusDirectedStep L 0 - torusStep L 4 = i + torusDirectedStep L 5 :=
    hvec 1 0 0 0 0 1 1 0 (-1) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have h5 : i + torusDirectedStep L 0 - torusStep L 5 = i + torusDirectedStep L 4 :=
    hvec 1 0 0 0 0 (-1) 1 0 1 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]; ring

/-- Diagonal of `H - z`. -/
def dg (σ : ℝ) (η : Torus3D L → Bool) (z : ℂ) (j : Torus3D L) : ℂ := (σ * signVal (η j) : ℝ) - z

/-- The recurrence of one column of the resolvent (compare the private `TraceBridge.torus_nn_resolvent_col_eq`). -/
lemma col_eq (σ : ℝ) (η : Torus3D L → Bool) {z : ℂ} {R : Matrix (Torus3D L) (Torus3D L) ℂ}
    (hR : (torusHam3DOf L σ η - z • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)) * R = 1) (y i : Torus3D L) :
    R i y = dg σ η z (i + torusDirectedStep L 0) * R (i + torusDirectedStep L 0) y -
      (R (i + torusDirectedStep L 1) y + R (i + torusDirectedStep L 2) y + R (i + torusDirectedStep L 3) y +
        R (i + torusDirectedStep L 4) y + R (i + torusDirectedStep L 5) y) -
      (if i + torusDirectedStep L 0 = y then (1 : ℂ) else 0) := by
  set j := i + torusDirectedStep L 0 with hj
  have hent := congrFun (congrFun hR j) y
  have hη : signVal (extendTorus L η (torusRep L j)) = signVal (η j) :=
    congrArg signVal (congrFun (restrictTorus_extendTorus L η) j)
  have hLHS : ((torusHam3DOf L σ η - z • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)) * R) j y =
      -(∑ k : Fin 6, R (j - torusStep L k) y) + dg σ η z j * R j y := by
    have hmv : ((torusHam3DOf L σ η - z • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)) * R) j y =
        ((torusHam3DOf L σ η - z • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)) *ᵥ (fun l => R l y)) j := rfl
    rw [hmv, torusHam3DOf_eq_torusHam3D, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, torusHam3D_mulVec, hη]
    unfold dg; push_cast; ring
  rw [hLHS, Matrix.one_apply, hj, step_shift_sum (fun l => R l y) i, ← hj] at hent
  linear_combination -hent

open Classical in
/-- Coefficients of the expansion after `k` steps. -/
def co (A : Finset (Torus3D L)) (d : Torus3D L → ℂ) : ℕ → Torus3D L → Torus3D L → ℂ
  | 0, i, p => if i ∈ A ∧ p = i then 1 else 0
  | k + 1, i, p => if i ∈ A then (if p = i then 1 else 0) else
      d (i + torusDirectedStep L 0) * co A d k (i + torusDirectedStep L 0) p -
        (co A d k (i + torusDirectedStep L 1) p + co A d k (i + torusDirectedStep L 2) p +
          co A d k (i + torusDirectedStep L 3) p + co A d k (i + torusDirectedStep L 4) p +
          co A d k (i + torusDirectedStep L 5) p)

open Classical in
/-- Term without resolvent entries after `k` steps. -/
def so (A : Finset (Torus3D L)) (d : Torus3D L → ℂ) (y : Torus3D L) : ℕ → Torus3D L → ℂ
  | 0, _ => 0
  | k + 1, i => if i ∈ A then 0 else
      d (i + torusDirectedStep L 0) * so A d y k (i + torusDirectedStep L 0) -
        (so A d y k (i + torusDirectedStep L 1) + so A d y k (i + torusDirectedStep L 2) +
          so A d y k (i + torusDirectedStep L 3) + so A d y k (i + torusDirectedStep L 4) +
          so A d y k (i + torusDirectedStep L 5)) -
        (if i + torusDirectedStep L 0 = y then 1 else 0)

variable {A A' : Finset (Torus3D L)} {d : Torus3D L → ℂ}

lemma add_step_mem {P : Torus3D L → Prop} {k : ℕ} {i : Torus3D L} (h : ∀ w ∈ reach L (k + 1), P (i + w)) (s : Fin 6) :
    ∀ w ∈ reach L k, P (i + torusDirectedStep L s + w) := fun w hw => by
  rw [add_assoc]; exact h _ (step_mem_reach s hw)

lemma self_of_reach {P : Torus3D L → Prop} {k : ℕ} {i : Torus3D L} (h : ∀ w ∈ reach L k, P (i + w)) : P i := by
  simpa using h 0 (zero_mem_reach k)

/-- The coefficients read `A` near `i` only. -/
lemma co_congr (p : Torus3D L) : ∀ (k : ℕ) (i : Torus3D L), (∀ w ∈ reach L k, (i + w ∈ A ↔ i + w ∈ A')) →
    co A d k i p = co A' d k i p
  | 0, i, h => by
    have h0 : i ∈ A ↔ i ∈ A' := self_of_reach (P := fun j => j ∈ A ↔ j ∈ A') h
    simp only [co, h0]
  | k + 1, i, h => by
    have h0 : i ∈ A ↔ i ∈ A' := self_of_reach (P := fun j => j ∈ A ↔ j ∈ A') h
    have hs := fun s => co_congr p k (i + torusDirectedStep L s) (add_step_mem (P := fun j => j ∈ A ↔ j ∈ A') h s)
    simp only [co, h0, hs]

lemma so_congr (y : Torus3D L) : ∀ (k : ℕ) (i : Torus3D L), (∀ w ∈ reach L k, (i + w ∈ A ↔ i + w ∈ A')) →
    so A d y k i = so A' d y k i
  | 0, _, _ => rfl
  | k + 1, i, h => by
    have h0 : i ∈ A ↔ i ∈ A' := self_of_reach (P := fun j => j ∈ A ↔ j ∈ A') h
    have hs := fun s => so_congr y k (i + torusDirectedStep L s) (add_step_mem (P := fun j => j ∈ A ↔ j ∈ A') h s)
    simp only [so, h0, hs]

/-- The coefficients vanish unless `p` is active and near `i`. -/
lemma co_supp {p : Torus3D L} : ∀ (k : ℕ) (i : Torus3D L), co A d k i p ≠ 0 → p ∈ A ∧ ∃ w ∈ reach L k, p = i + w
  | 0, i, h => by
    simp only [co] at h
    split_ifs at h with h1
    · obtain ⟨h1, rfl⟩ := h1
      exact ⟨h1, 0, zero_mem_reach 0, (add_zero _).symm⟩
    · exact absurd rfl h
  | k + 1, i, h => by
    simp only [co] at h
    split_ifs at h with h1 h2
    · subst h2; exact ⟨h1, 0, zero_mem_reach _, (add_zero _).symm⟩
    · exact absurd rfl h
    · have key : ∃ s : Fin 6, co A d k (i + torusDirectedStep L s) p ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h (by simp only [hc]; ring)
      obtain ⟨s, hs⟩ := key
      obtain ⟨h3, w, hw, rfl⟩ := co_supp k _ hs
      exact ⟨h3, _, step_mem_reach s hw, add_assoc _ _ _⟩

/-- **Path expansion of a column** at a certified site. -/
theorem path_one {f : Torus3D L → ℂ} {y : Torus3D L}
    (hf : ∀ i, f i = d (i + torusDirectedStep L 0) * f (i + torusDirectedStep L 0) -
      (f (i + torusDirectedStep L 1) + f (i + torusDirectedStep L 2) + f (i + torusDirectedStep L 3) +
        f (i + torusDirectedStep L 4) + f (i + torusDirectedStep L 5)) -
      (if i + torusDirectedStep L 0 = y then (1 : ℂ) else 0)) :
    ∀ (k : ℕ) (i : Torus3D L), i ∈ torusGoodSet L A k → f i = (∑ p, co A d k i p * f p) + so A d y k i
  | 0, i, hi => by
    have hiA : i ∈ A := by unfold torusGoodSet at hi; rwa [goodSet_zero] at hi
    simp [co, so, hiA]
  | k + 1, i, hi => by
    by_cases hiA : i ∈ A
    · simp [co, so, hiA]
    · have hstep := ((mem_goodSet_iff _ A (k + 1) i).mp hi).resolve_left hiA
      have hs := fun s => path_one hf k (i + torusDirectedStep L s) ((mem_goodSet_iff _ A k _).mpr (hstep s))
      have e : ∑ p, co A d (k + 1) i p * f p =
          d (i + torusDirectedStep L 0) * (∑ p, co A d k (i + torusDirectedStep L 0) p * f p) -
          ((∑ p, co A d k (i + torusDirectedStep L 1) p * f p) + (∑ p, co A d k (i + torusDirectedStep L 2) p * f p) +
            (∑ p, co A d k (i + torusDirectedStep L 3) p * f p) + (∑ p, co A d k (i + torusDirectedStep L 4) p * f p) +
            (∑ p, co A d k (i + torusDirectedStep L 5) p * f p)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [co, hiA, ↓reduceIte]; ring
      rw [e]
      simp only [so, hiA, ↓reduceIte]
      rw [hf i, hs 0, hs 1, hs 2, hs 3, hs 4, hs 5]; ring

open Classical in
/-- The sum over all sites is a sum over the displacements in `reach k`. -/
lemma sum_reach (k : ℕ) (i : Torus3D L) (f : Torus3D L → ℂ) :
    ∑ p, co A d k i p * f p = ∑ w ∈ reach L k, co A d k i (i + w) * (if i + w ∈ A then f (i + w) else 0) := by
  rw [← Finset.sum_image (f := fun p => co A d k i p * if p ∈ A then f p else 0) (g := fun w => i + w)
    (fun a _ b _ h => add_left_cancel h)]
  symm
  refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_).trans (Finset.sum_congr rfl fun p _ => ?_)
  · have h0 : co A d k i p = 0 := by
      by_contra h
      obtain ⟨-, w, hw, rfl⟩ := co_supp k i h
      exact hp (Finset.mem_image_of_mem _ hw)
    rw [h0, zero_mul]
  · by_cases hpA : p ∈ A
    · rw [ite_eq_left hpA]
    · have h0 : co A d k i p = 0 := by
        by_contra h
        exact hpA (co_supp k i h).1
      rw [h0, zero_mul, zero_mul]

/-- The term without resolvent entries for two sites. -/
def so2 (A : Finset (Torus3D L)) (d : Torus3D L → ℂ) (k : ℕ) (x y : Torus3D L) : ℂ :=
  (∑ w ∈ reach L k, co A d k x (x + w) * so A d (x + w) k y) + so A d y k x

open Classical in
/-- **Path expansion at two certified sites.** -/
theorem path_two (σ : ℝ) (η : Torus3D L → Bool) {z : ℂ} {R : Matrix (Torus3D L) (Torus3D L) ℂ}
    (hR : (torusHam3DOf L σ η - z • (1 : Matrix (Torus3D L) (Torus3D L) ℂ)) * R = 1) (hs : Rᵀ = R)
    {k : ℕ} {x y : Torus3D L} (hx : x ∈ torusGoodSet L A k) (hy : y ∈ torusGoodSet L A k) :
    R x y = (∑ w ∈ reach L k, ∑ w' ∈ reach L k, co A (dg σ η z) k x (x + w) * co A (dg σ η z) k y (y + w') *
      (if x + w ∈ A ∧ y + w' ∈ A then R (x + w) (y + w') else 0)) + so2 A (dg σ η z) k x y := by
  have hsym : ∀ i j, R i j = R j i := fun i j => (congrFun (congrFun hs j) i).symm ▸ rfl
  have h1 := path_one (A := A) (y := y) (col_eq σ η hR y) k x hx
  rw [sum_reach] at h1
  have h2 : ∀ w, (if x + w ∈ A then R (x + w) y else 0) = (∑ w' ∈ reach L k, co A (dg σ η z) k y (y + w') *
      (if x + w ∈ A ∧ y + w' ∈ A then R (x + w) (y + w') else 0)) +
        if x + w ∈ A then so A (dg σ η z) (x + w) k y else 0 := fun w => by
    by_cases hw : x + w ∈ A
    · have h3 := path_one (A := A) (y := x + w) (col_eq σ η hR (x + w)) k y hy
      rw [sum_reach] at h3
      simp only [hw, true_and, ↓reduceIte]
      rw [hsym, h3]
      congr 1
      refine Finset.sum_congr rfl fun w' _ => ?_
      rw [hsym (y + w') (x + w)]
    · simp [hw]
  rw [h1, so2, ← add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [h2 w, mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun w' _ => (mul_assoc _ _ _).symm
  · by_cases hw : x + w ∈ A
    · rw [ite_eq_left hw]
    · have h0 : co A (dg σ η z) k x (x + w) = 0 := by
        by_contra h
        exact hw (co_supp k x h).1
      rw [h0, zero_mul, zero_mul]

end

end Anderson3D.Bdry
