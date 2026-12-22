import Anderson3D.AugSweepObs

/-!
# The augmented sweep, part 20: row sums of the stacked observables

* `ap v i`: the value of the linear functional of the output index `i` at `v`: `v x`, or `v x + c v (x + u)` for a
  measurement row. `hh g i j` is the stacked kernel of `g`.
* `hh_row`: if the rows of `g` have squares at most `β`, the rows of `hh g` have squares at most `16 (k + 1) β`.
* `obsK_eq`: the kernel of a record on its live indices is `t h κ(h)` with `h = hh g`.
* `obsK_row`, `obsK_diff`: row sums of the kernel and of the difference of two kernels.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Anderson3D Anderson3D.Operator
open AndersonTools
open AndersonTools.Traces (vecNormSq vecNorm OpNormLe)

noncomputable section

set_option linter.unusedSectionVars false

variable {L : ℕ} [NeZero L] {k : ℕ}

/-- The functional of an output index. -/
def ap (sh : Fin k → Diffu.Shape) (v : Torus3D L → ℂ) : Torus3D L ⊕ Mix L k → ℂ
  | Sum.inl x => v x
  | Sum.inr m => v m.1 + Diffu.coef (sh m.2).2 * v (m.1 + projTorus L (sh m.2).1)

/-- The stacked kernel. -/
def hh (sh : Fin k → Diffu.Shape) (g : Matrix (Torus3D L) (Torus3D L) ℂ) :
    Matrix (Torus3D L ⊕ Mix L k) (Torus3D L ⊕ Mix L k) ℂ := fun i j => ap sh (fun x => ap sh (g x) j) i

lemma shape_norm (c : Bool) : ‖Diffu.coef c‖ = 1 := by unfold Diffu.coef; split_ifs <;> simp

variable (sh : Fin k → Diffu.Shape)

lemma ap_inr_sq (v : Torus3D L → ℂ) (m : Mix L k) :
    ‖ap sh v (Sum.inr m)‖ ^ 2 ≤ 2 * (‖v m.1‖ ^ 2 + ‖v (m.1 + projTorus L (sh m.2).1)‖ ^ 2) := by
  have h1 : ‖ap sh v (Sum.inr m)‖ ≤ ‖v m.1‖ + ‖v (m.1 + projTorus L (sh m.2).1)‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, shape_norm, one_mul]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_nonneg (‖v m.1‖ - ‖v (m.1 + projTorus L (sh m.2).1)‖)]

lemma ap_sum_sq (v : Torus3D L → ℂ) : ∑ j, ‖ap sh v j‖ ^ 2 ≤ (1 + 4 * k) * ∑ x, ‖v x‖ ^ 2 := by
  rw [Fintype.sum_sum_type, add_mul, one_mul]
  refine add_le_add le_rfl ?_
  refine (Finset.sum_le_sum fun m _ => ap_inr_sq sh v m).trans ?_
  rw [Fintype.sum_prod_type_right]
  have h1 : ∀ o : Fin k, ∑ i : Torus3D L, 2 * (‖v i‖ ^ 2 + ‖v (i + projTorus L (sh o).1)‖ ^ 2) = 4 * ∑ x, ‖v x‖ ^ 2 := fun o => by
    rw [← Finset.mul_sum, Finset.sum_add_distrib,
      Fintype.sum_equiv (Equiv.addRight (projTorus L (sh o).1)) (fun i => ‖v (i + projTorus L (sh o).1)‖ ^ 2)
        (fun x => ‖v x‖ ^ 2) fun _ => rfl]
    ring
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- **Rows of the stacked kernel.** -/
theorem hh_row {g : Matrix (Torus3D L) (Torus3D L) ℂ} {β : ℝ} (hβ : 0 ≤ β) (hg : ∀ x, ∑ y, ‖g x y‖ ^ 2 ≤ β)
    (i : Torus3D L ⊕ Mix L k) : ∑ j, ‖hh sh g i j‖ ^ 2 ≤ 16 * (k + 1) * β := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : ∀ x, ∑ j, ‖ap sh (g x) j‖ ^ 2 ≤ (1 + 4 * k) * β := fun x =>
    (ap_sum_sq sh (g x)).trans (mul_le_mul_of_nonneg_left (hg x) (by positivity))
  rcases i with x | m
  · refine (h1 x).trans (mul_le_mul_of_nonneg_right ?_ hβ); linarith
  · refine (Finset.sum_le_sum fun j _ => ap_inr_sq sh (fun x => ap sh (g x) j) m).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left (add_le_add (h1 _) (h1 _)) zero_le_two).trans ?_
    have := mul_nonneg hk hβ
    nlinarith

lemma ap_swap (g : Matrix (Torus3D L) (Torus3D L) ℂ) (i j : Torus3D L ⊕ Mix L k) :
    ap sh (fun x => ap sh (g x) j) i = ap sh (fun y => ap sh (fun x => g x y) i) j := by
  rcases i with x | m <;> rcases j with y | m' <;> simp only [ap]
  ring

lemma hh_symm {g : Matrix (Torus3D L) (Torus3D L) ℂ} (hg : ∀ x y, g x y = g y x) (i j : Torus3D L ⊕ Mix L k) :
    hh sh g i j = hh sh g j i := by
  unfold hh
  rw [ap_swap]
  have : (fun y => ap sh (fun x => g x y) i) = fun y => ap sh (g y) i := by
    funext y; congr 1; funext x; exact hg x y
  rw [this]

lemma hh_sub (g g' : Matrix (Torus3D L) (Torus3D L) ℂ) (i j : Torus3D L ⊕ Mix L k) :
    hh sh (g - g') i j = hh sh g i j - hh sh g' i j := by
  unfold hh
  rcases i with x | m <;> rcases j with y | m' <;> simp only [ap, Matrix.sub_apply] <;> ring

/-- The matrix cut to a set of sites. -/
def cutG (D : Finset (Torus3D L)) (g : Matrix (Torus3D L) (Torus3D L) ℂ) : Matrix (Torus3D L) (Torus3D L) ℂ :=
  fun x y => if x ∈ D ∧ y ∈ D then g x y else 0

variable {κ : ℂ →+* ℂ} {r : Diffu.StageRec L} {t : ℝ}

/-- The sites which an index touches are live. -/
lemma ap_congr {r : Diffu.StageRec L} {i : Torus3D L ⊕ Mix L k} (hi : i ∈ liveO r sh) {v w : Torus3D L → ℂ}
    (h : ∀ x ∈ r.D, v x = w x) : ap sh v i = ap sh w i := by
  rcases i with x | m
  · exact h x (mem_liveO_inl.1 hi)
  · obtain ⟨h1, h2⟩ := mem_liveO_inr.1 hi
    simp only [ap]; rw [h _ h1, h _ h2]

lemma hh_cut {r : Diffu.StageRec L} {i j : Torus3D L ⊕ Mix L k} (hi : i ∈ liveO r sh) (hj : j ∈ liveO r sh)
    (g : Matrix (Torus3D L) (Torus3D L) ℂ) : hh sh (cutG r.D g) i j = hh sh g i j := by
  unfold hh
  refine ap_congr sh hi fun x hx => ap_congr sh hj fun y hy => ?_
  exact ite_eq_left ⟨hx, hy⟩

lemma row_dot {m : Mix L k} (h : (Sum.inr m : Torus3D L ⊕ Mix L k) ∈ liveO r sh) (v : Torus3D L → ℂ) :
    r.row (sh m.2) m.1 ⬝ᵥ v = ap sh v (Sum.inr m) := by
  unfold Diffu.StageRec.row
  rw [ite_eq_left (mem_liveO_inr.1 h), add_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct, one_mul,
    one_mul, smul_eq_mul]
  rfl

/-- **The kernel of a record.** -/
theorem obsK_eq (h : Padded r) (i j : Torus3D L ⊕ Mix L k) : obsK κ r sh t i j =
    if i ∈ liveO r sh ∧ j ∈ liveO r sh then t * (hh sh r.g i j * κ (hh sh r.g i j)) else 0 := by
  have hB : ∀ (x : Torus3D L) (m : Mix L k), obsB κ r sh t x m =
      if (Sum.inl x : Torus3D L ⊕ Mix L k) ∈ liveO r sh ∧ (Sum.inr m : Torus3D L ⊕ Mix L k) ∈ liveO r sh then
        t * (hh sh r.g (Sum.inl x) (Sum.inr m) * κ (hh sh r.g (Sum.inl x) (Sum.inr m))) else 0 := fun x m => by
    by_cases hm : (Sum.inr m : Torus3D L ⊕ Mix L k) ∈ liveO r sh
    · have e : (r.g *ᵥ r.row (sh m.2) m.1) x = hh sh r.g (Sum.inl x) (Sum.inr m) := by
        rw [Matrix.mulVec, dotProduct_comm, row_dot sh hm]; rfl
      by_cases hx : x ∈ r.D
      · rw [ite_eq_left ⟨mem_liveO_inl.2 hx, hm⟩]; unfold obsB; rw [e]
      · rw [ite_eq_right fun h' => hx (mem_liveO_inl.1 h'.1)]
        have e0 : hh sh r.g (Sum.inl x) (Sum.inr m) = 0 := by
          simp only [hh, ap, h.g x _ (Or.inl hx), mul_zero, add_zero]
        unfold obsB; rw [e, e0, zero_mul, mul_zero]
    · rw [ite_eq_right fun h' => hm h'.2, obsB_dead x hm]
  have hN : ∀ x y : Torus3D L, x ∉ r.D ∨ y ∉ r.D → obsN κ r t x y = 0 := fun x y hxy => by
    unfold obsN; rw [h.g x y hxy, zero_mul, mul_zero]
  rcases i with x | m <;> rcases j with y | m'
  · change obsN κ r t x y = _
    split_ifs with hl
    · rfl
    · refine hN x y ?_
      by_contra hc
      push Not at hc
      exact hl ⟨mem_liveO_inl.2 hc.1, mem_liveO_inl.2 hc.2⟩
  · exact hB x m'
  · change obsB κ r sh t y m = _
    rw [hB, hh_symm sh h.symm (Sum.inr m) (Sum.inl y)]
    exact if_congr and_comm rfl rfl
  · change obsC κ r sh t m m' = _
    split_ifs with hl
    · unfold obsC
      have e : r.row (sh m.2) m.1 ⬝ᵥ (r.g *ᵥ r.row (sh m'.2) m'.1) = hh sh r.g (Sum.inr m) (Sum.inr m') := by
        rw [row_dot sh hl.1]
        unfold hh
        congr 1
        funext x
        rw [Matrix.mulVec, dotProduct_comm, row_dot sh hl.2]
      rw [e]
    · refine obsC_dead ?_
      by_contra hc
      push Not at hc
      exact hl hc

/-- **Row sums of the kernel.** -/
theorem obsK_row (h : Padded r) (iso : ∀ z, ‖κ z‖ = ‖z‖) (ht : 0 ≤ t) {β : ℝ} (hβ : 0 ≤ β)
    (hg : ∀ x ∈ r.D, t * ∑ y ∈ r.D, ‖r.g x y‖ ^ 2 ≤ β) (i : Torus3D L ⊕ Mix L k) :
    ∑ j, ‖obsK κ r sh t i j‖ ≤ 16 * (k + 1) * β := by
  have h1 : ∀ x, ∑ y, ‖((Real.sqrt t : ℂ) • r.g) x y‖ ^ 2 ≤ β := fun x => by
    have e : ∀ y, ‖((Real.sqrt t : ℂ) • r.g) x y‖ ^ 2 = t * ‖r.g x y‖ ^ 2 := fun y => by
      rw [Matrix.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht]
    simp only [e, ← Finset.mul_sum]
    by_cases hx : x ∈ r.D
    · refine le_trans (le_of_eq ?_) (hg x hx)
      rw [Finset.sum_subset (Finset.subset_univ r.D) fun y _ hy => by rw [h.g x y (Or.inr hy), norm_zero, zero_pow two_ne_zero]]
    · rw [Finset.sum_eq_zero fun y _ => by rw [h.g x y (Or.inl hx), norm_zero, zero_pow two_ne_zero], mul_zero]; exact hβ
  refine (Finset.sum_le_sum fun j _ => ?_).trans (hh_row sh hβ h1 i)
  have e : hh sh ((Real.sqrt t : ℂ) • r.g) i j = Real.sqrt t * hh sh r.g i j := by
    unfold hh
    rcases i with x | m <;> rcases j with y | m' <;> simp only [ap, Matrix.smul_apply, smul_eq_mul] <;> ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht, obsK_eq sh h]
  split_ifs
  · rw [norm_mul, norm_mul, iso, Complex.norm_real, Real.norm_of_nonneg ht, sq]
  · rw [norm_zero]; positivity

/-- **Row sums of a difference of two kernels** `t h κ(h)`: Cauchy–Schwarz. -/
theorem hh_diff (iso : ∀ z, ‖κ z‖ = ‖z‖) (ht : 0 ≤ t) {g g' : Matrix (Torus3D L) (Torus3D L) ℂ} {β δ : ℝ} (hβ : 0 ≤ β)
    (hδ : 0 ≤ δ) (h1 : ∀ x, t * ∑ y, ‖g x y‖ ^ 2 ≤ β ^ 2) (h2 : ∀ x, t * ∑ y, ‖g' x y‖ ^ 2 ≤ β ^ 2)
    (h3 : ∀ x, t * ∑ y, ‖g' x y - g x y‖ ^ 2 ≤ δ ^ 2) (i : Torus3D L ⊕ Mix L k) :
    ∑ j, ‖(t : ℂ) * (hh sh g' i j * κ (hh sh g' i j)) - t * (hh sh g i j * κ (hh sh g i j))‖ ≤
      32 * (k + 1) * (β * δ) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key : ∀ (f : Matrix (Torus3D L) (Torus3D L) ℂ) (c : ℝ), (∀ x, t * ∑ y, ‖f x y‖ ^ 2 ≤ c ^ 2) →
      t * ∑ j, ‖hh sh f i j‖ ^ 2 ≤ 16 * (k + 1) * c ^ 2 := fun f c hf => by
    rcases ht.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; positivity
    · have h4 := hh_row sh (g := f) (β := c ^ 2 / t) (by positivity) (fun x => by
        rw [le_div_iff₀ h0, mul_comm]; exact hf x) i
      calc _ ≤ t * (16 * (k + 1) * (c ^ 2 / t)) := mul_le_mul_of_nonneg_left h4 ht
        _ = _ := by field_simp
  have a1 := key g β h1
  have a2 := key g' β h2
  have a3 := key (g' - g) δ h3
  set s := Real.sqrt t with hs
  have hs2 : s ^ 2 = t := Real.sq_sqrt ht
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hle : ∀ j, ‖(t : ℂ) * (hh sh g' i j * κ (hh sh g' i j)) - t * (hh sh g i j * κ (hh sh g i j))‖ ≤
      (s * ‖hh sh (g' - g) i j‖) * (s * ‖hh sh g' i j‖) + (s * ‖hh sh (g' - g) i j‖) * (s * ‖hh sh g i j‖) := fun j => by
    rw [hh_sub]
    set u := hh sh g' i j
    set v := hh sh g i j
    have e : (t : ℂ) * (u * κ u) - t * (v * κ v) = t * ((u - v) * κ u + v * κ (u - v)) := by rw [map_sub]; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
    have h4 : ‖(u - v) * κ u + v * κ (u - v)‖ ≤ ‖u - v‖ * ‖u‖ + ‖v‖ * ‖u - v‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul, iso, iso])
    refine (mul_le_mul_of_nonneg_left h4 ht).trans (le_of_eq ?_)
    rw [← hs2]; ring
  have cs : ∀ f f' : Torus3D L ⊕ Mix L k → ℝ, ∀ c c' : ℝ, 0 ≤ c → 0 ≤ c' → t * ∑ j, f j ^ 2 ≤ 16 * (k + 1) * c ^ 2 →
      t * ∑ j, f' j ^ 2 ≤ 16 * (k + 1) * c' ^ 2 → ∑ j, (s * f j) * (s * f' j) ≤ 16 * (k + 1) * (c * c') := by
    intro f f' c c' hc hc' hf hf'
    have hm : (0 : ℝ) ≤ 16 * (k + 1) := by positivity
    have q0 := Real.sqrt_nonneg (16 * ((k : ℝ) + 1))
    have q2 := Real.sq_sqrt hm
    have hsq : ∀ (h : Torus3D L ⊕ Mix L k → ℝ) (d : ℝ), t * ∑ j, h j ^ 2 ≤ 16 * (k + 1) * d ^ 2 →
        ∑ j, (s * h j) ^ 2 ≤ (Real.sqrt (16 * (k + 1)) * d) ^ 2 := fun h d hd => by
      rw [mul_pow, q2]
      refine le_trans (le_of_eq ?_) hd
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, hs2]
    refine (sum_mul_le_of_sq Finset.univ (fun j => s * f j) (fun j => s * f' j) (mul_nonneg q0 hc) (mul_nonneg q0 hc')
      (hsq f c hf) (hsq f' c' hf')).trans (le_of_eq ?_)
    calc _ = Real.sqrt (16 * (k + 1)) ^ 2 * (c * c') := by ring
      _ = _ := by rw [q2]
  refine (Finset.sum_le_sum fun j _ => hle j).trans ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add (cs _ _ δ β hδ hβ a3 a2) (cs _ _ δ β hδ hβ a3 a1)).trans (le_of_eq (by ring))

end

end Anderson3D.AugSweep
