import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# The augmented sweep, part 1: exact elimination

Lemmas 5.2 and 5.3 of the diffusion paper, for abstract data. A sweep is a sequence of kernels `M k` on a finite index
set with decreasing live sets `S k`. At a slot there is at most one pivot `x`, with weight `θ k`, and

`M (k+1) = 1_S ( M k + (M k)_{:x} θ / (1 - θ (M k)_xx) (M k)_{x:} ) 1_S + J k`, `S = S (k+1)`.

* `SweepData`: these data. No size of `J` is assumed.
* `ext`: the backward extension of a test `v` on the final live set: zero at an index lost without a pivot.
* `one_update`: the identity of one slot.
* `elimination`: `(M n v)_i = ((M 0 + ∑ J) u)_i` on the final set, and `u_x = θ ((M 0 + ∑ J) u)_x` at every pivot.
* `ext_bound`: a bound of the extension by a positive weight on the pivots.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One sweep of `n` slots on the index set `ι`. `piv k` is the pivot of slot `k`, if there is one. -/
structure SweepData (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) where
  M : ℕ → Matrix ι ι ℂ
  S : ℕ → Finset ι
  piv : ℕ → Option ι
  θ : ℕ → ℂ
  J : ℕ → Matrix ι ι ℂ
  anti : ∀ k < n, S (k + 1) ⊆ S k
  piv_mem : ∀ k < n, ∀ x, piv k = some x → x ∈ S k ∧ x ∉ S (k + 1)
  /-- the pivot denominator does not vanish -/
  den : ∀ k < n, ∀ x, piv k = some x → 1 - θ k * M k x x ≠ 0
  /-- records live on the surviving indices -/
  J_supp : ∀ k < n, ∀ i l, i ∉ S (k + 1) ∨ l ∉ S (k + 1) → J k i l = 0
  /-- slot with a pivot -/
  step_piv : ∀ k < n, ∀ x, piv k = some x → ∀ i ∈ S (k + 1), ∀ l ∈ S (k + 1),
    M (k + 1) i l = M k i l + M k i x * (θ k / (1 - θ k * M k x x)) * M k x l + J k i l
  /-- slot without a pivot -/
  step_none : ∀ k < n, piv k = none → ∀ i ∈ S (k + 1), ∀ l ∈ S (k + 1),
    M (k + 1) i l = M k i l + J k i l

namespace SweepData

variable {n : ℕ} (D : SweepData ι n)

/-- Value of the extension at the pivot `x` of slot `k`, from the values `u` on the later live set. -/
def pivVal (k : ℕ) (x : ι) (u : ι → ℂ) : ℂ :=
  D.θ k / (1 - D.θ k * D.M k x x) * ∑ l ∈ D.S (k + 1), D.M k x l * u l

/-- One backward step of the extension. -/
def back (k : ℕ) (u : ι → ℂ) : ι → ℂ :=
  match D.piv k with
  | none => u
  | some x => Function.update u x (D.pivVal k x u)

/-- Backward extension after undoing `j` slots: `extB j` lives at time `n - j`. -/
def extB (v : ι → ℂ) : ℕ → ι → ℂ
  | 0 => fun i => if i ∈ D.S n then v i else 0
  | j + 1 => D.back (n - (j + 1)) (extB v j)

/-- The extension at time `k`. -/
def extAt (v : ι → ℂ) (k : ℕ) : ι → ℂ := D.extB v (n - k)

/-- The full extension. -/
def ext (v : ι → ℂ) : ι → ℂ := D.extAt v 0

lemma extAt_end (v : ι → ℂ) : D.extAt v n = fun i => if i ∈ D.S n then v i else 0 := by
  unfold extAt; rw [Nat.sub_self]; rfl

lemma extAt_step (v : ι → ℂ) {k : ℕ} (hk : k < n) :
    D.extAt v k = D.back k (D.extAt v (k + 1)) := by
  unfold extAt
  obtain ⟨j, hj⟩ : ∃ j, n - k = j + 1 := ⟨n - k - 1, by omega⟩
  rw [hj, show n - (k + 1) = j by omega]
  change D.back (n - (j + 1)) _ = _
  rw [show n - (j + 1) = k by omega]

lemma S_anti {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) : D.S k ⊆ D.S j := by
  induction k, hjk using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ m _ ih => exact (D.anti m (by omega)).trans (ih (by omega))

/-- Off the pivot nothing changes in a backward step. -/
lemma back_of_ne {k : ℕ} {u : ι → ℂ} {i : ι} (h : ∀ x, D.piv k = some x → i ≠ x) :
    D.back k u i = u i := by
  unfold back
  cases hp : D.piv k with
  | none => rfl
  | some x => exact Function.update_of_ne (h x hp) _ _

lemma back_piv {k : ℕ} {u : ι → ℂ} {x : ι} (h : D.piv k = some x) :
    D.back k u x = D.pivVal k x u := by
  unfold back; rw [h]; exact Function.update_self _ _ _

/-- The extension at time `k` vanishes off the live set. -/
lemma extAt_supp (v : ι → ℂ) {k : ℕ} (hk : k ≤ n) {i : ι} (hi : i ∉ D.S k) : D.extAt v k i = 0 := by
  induction hk using Nat.decreasingInduction with
  | self => rw [D.extAt_end v]; simp [hi]
  | of_succ k hk ih =>
    rw [D.extAt_step v hk, D.back_of_ne (fun x hx h => hi (by rw [h]; exact (D.piv_mem k hk x hx).1))]
    exact ih fun h => hi (D.anti k hk h)

/-- Later live indices keep their value. -/
lemma extAt_eq_of_mem (v : ι → ℂ) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) {i : ι} (hi : i ∈ D.S k) :
    D.extAt v j i = D.extAt v k i := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [ih (by omega) (D.anti m (by omega) hi), D.extAt_step v (show m < n by omega)]
    exact D.back_of_ne fun x hx h => (D.piv_mem m (by omega) x hx).2 (h ▸ hi)

lemma ext_eq_final (v : ι → ℂ) {i : ι} (hi : i ∈ D.S n) : D.ext v i = v i := by
  unfold ext
  rw [D.extAt_eq_of_mem v (Nat.zero_le n) le_rfl hi, D.extAt_end v]; simp [hi]

/-- An index which is lost at a slot and is not its pivot gets the value zero. -/
lemma ext_lost (v : ι → ℂ) {k : ℕ} (hk : k < n) {i : ι} (hi : i ∈ D.S k) (hi' : i ∉ D.S (k + 1))
    (hp : D.piv k ≠ some i) : D.ext v i = 0 := by
  unfold ext
  rw [D.extAt_eq_of_mem v (Nat.zero_le k) hk.le hi, D.extAt_step v hk,
    D.back_of_ne (fun x hx h => hp (hx.trans (congrArg some h.symm)))]
  exact D.extAt_supp v hk hi'

/-- Sum over the live set at time `k` of a function times the extension. -/
lemma sum_extAt (v : ι → ℂ) {k : ℕ} (hk : k < n) (f : ι → ℂ) :
    ∑ l ∈ D.S k, f l * D.extAt v k l =
      ∑ l ∈ D.S (k + 1), f l * D.extAt v (k + 1) l +
        (match D.piv k with
          | none => 0
          | some x => f x * D.pivVal k x (D.extAt v (k + 1))) := by
  have hsub := D.anti k hk
  rw [← Finset.sum_sdiff hsub, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [D.extAt_eq_of_mem v (Nat.le_succ k) hk hl]
  · cases hp : D.piv k with
    | none =>
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [D.extAt_step v hk, D.back_of_ne (fun x hx => by rw [hp] at hx; cases hx),
        D.extAt_supp v hk (Finset.mem_sdiff.1 hl).2, mul_zero]
    | some x =>
      have hx := D.piv_mem k hk x hp
      rw [Finset.sum_eq_single_of_mem x (Finset.mem_sdiff.2 hx)]
      · rw [D.extAt_step v hk, D.back_piv hp]
      · intro l hl hne
        rw [D.extAt_step v hk, D.back_of_ne (fun y hy => by
            rw [hp] at hy; cases hy; exact hne),
          D.extAt_supp v hk (Finset.mem_sdiff.1 hl).2, mul_zero]

/-- **The identity of one slot.** -/
theorem one_update (v : ι → ℂ) {k : ℕ} (hk : k < n) {i : ι} (hi : i ∈ D.S (k + 1)) :
    ∑ l ∈ D.S (k + 1), D.M (k + 1) i l * D.extAt v (k + 1) l =
      ∑ l ∈ D.S k, D.M k i l * D.extAt v k l + ∑ l, D.J k i l * D.ext v l := by
  have hJ : ∑ l, D.J k i l * D.ext v l = ∑ l ∈ D.S (k + 1), D.J k i l * D.extAt v (k + 1) l := by
    rw [← Finset.sum_subset (Finset.subset_univ (D.S (k + 1)))
      (fun l _ hl => by rw [D.J_supp k hk i l (Or.inr hl), zero_mul])]
    refine Finset.sum_congr rfl fun l hl => ?_
    unfold ext; rw [D.extAt_eq_of_mem v (Nat.zero_le _) hk hl]
  rw [hJ, D.sum_extAt v hk (fun l => D.M k i l)]
  cases hp : D.piv k with
  | none =>
    rw [add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [D.step_none k hk hp i hi l hl]; ring
  | some x =>
    simp only [pivVal]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [D.step_piv k hk x hp i hi l hl]; ring

/-- The sum of the records. -/
def Jtot : Matrix ι ι ℂ := ∑ k ∈ Finset.range n, D.J k

/-- The identity from the start to time `k`. -/
theorem partial_elim (v : ι → ℂ) {k : ℕ} (hk : k ≤ n) {i : ι} (hi : i ∈ D.S k) :
    ∑ l ∈ D.S k, D.M k i l * D.extAt v k l =
      ∑ l ∈ D.S 0, D.M 0 i l * D.ext v l +
        ∑ j ∈ Finset.range k, ∑ l, D.J j i l * D.ext v l := by
  induction k with
  | zero => simp [ext]
  | succ k ih =>
    rw [D.one_update v hk hi, ih (by omega) (D.anti k hk hi), Finset.sum_range_succ, add_assoc]

/-- A record after the loss of `i` does not see the row `i`. -/
lemma J_row_zero {j k : ℕ} (hkj : k ≤ j) (hj : j < n) {i : ι} (hi : i ∉ D.S (k + 1)) (l : ι) :
    D.J j i l = 0 :=
  D.J_supp j hj i l (Or.inl fun h => hi (D.S_anti (by omega) hj h))

/-- **Exact elimination.** `u = D.ext v`, `J = D.Jtot`. -/
theorem elimination (v : ι → ℂ) :
    (∀ i ∈ D.S n, ∑ l ∈ D.S n, D.M n i l * v l =
      ∑ l ∈ D.S 0, D.M 0 i l * D.ext v l + (D.Jtot *ᵥ D.ext v) i) ∧
    (∀ k < n, ∀ x, D.piv k = some x → D.ext v x =
      D.θ k * (∑ l ∈ D.S 0, D.M 0 x l * D.ext v l + (D.Jtot *ᵥ D.ext v) x)) := by
  have hJ : ∀ i, (D.Jtot *ᵥ D.ext v) i =
      ∑ j ∈ Finset.range n, ∑ l, D.J j i l * D.ext v l := fun i => by
    simp only [Matrix.mulVec, dotProduct, Jtot, Matrix.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  refine ⟨fun i hi => ?_, fun k hk x hp => ?_⟩
  · rw [hJ, ← D.partial_elim v le_rfl hi]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [D.extAt_end v]; simp [hl]
  · have hx := D.piv_mem k hk x hp
    have h1 := D.partial_elim v hk.le hx.1
    have h2 : ∑ j ∈ Finset.range n, ∑ l, D.J j x l * D.ext v l =
        ∑ j ∈ Finset.range k, ∑ l, D.J j x l * D.ext v l := by
      refine (Finset.sum_subset (Finset.range_subset_range.2 hk.le) fun j hj hj' => ?_).symm
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [D.J_row_zero (not_lt.1 fun h => hj' (Finset.mem_range.2 h)) (Finset.mem_range.1 hj) hx.2 l,
        zero_mul]
    rw [hJ, h2, ← h1, D.sum_extAt v hk (fun l => D.M k x l), hp]
    have h3 : D.ext v x = D.pivVal k x (D.extAt v (k + 1)) := by
      unfold ext
      rw [D.extAt_eq_of_mem v (Nat.zero_le k) hk.le hx.1, D.extAt_step v hk, D.back_piv hp]
    have hd := D.den k hk x hp
    rw [h3]
    simp only [pivVal]
    field_simp
    ring

/-- **Bound of the extension.** `X` contains all pivots, `d` is a positive weight on `X`. -/
theorem ext_bound (v : ι → ℂ) (X : Finset ι) (d : ι → ℝ) {ρ κ b : ℝ} (hρ : ρ < 1) (hκ : 0 ≤ κ)
    (hb : κ ≤ (1 - ρ) * b)
    (hv : ∀ i ∈ D.S n, ‖v i‖ ≤ 1) (hX : ∀ i ∈ X, i ∉ D.S n) (hpX : ∀ k < n, ∀ x, D.piv k = some x → x ∈ X)
    (hd : ∀ x ∈ X, 0 < d x)
    (hθ : ∀ k < n, ∀ x, D.piv k = some x → ‖D.θ k * D.M k x x‖ < 1)
    (hbit : ∀ k < n, ∀ x, D.piv k = some x →
      ‖D.θ k‖ * ∑ l ∈ D.S k ∩ X, ‖D.M k x l‖ * d l ≤ ρ * d x)
    (hres : ∀ k < n, ∀ x, D.piv k = some x →
      ‖D.θ k‖ * ∑ l ∈ D.S k \ X, ‖D.M k x l‖ ≤ κ * d x) :
    (∀ i ∈ X, ‖D.ext v i‖ ≤ b * d i) ∧ ∀ i ∉ X, ‖D.ext v i‖ ≤ 1 := by
  have hb0 : 0 ≤ b := by
    by_contra h
    have := mul_neg_of_pos_of_neg (sub_pos.2 hρ) (not_le.1 h)
    linarith
  have key : ∀ k ≤ n, (∀ i ∈ X, ‖D.extAt v k i‖ ≤ b * d i) ∧ ∀ i ∉ X, ‖D.extAt v k i‖ ≤ 1 := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self =>
      rw [D.extAt_end v]
      refine ⟨fun i hi => ?_, fun i _ => ?_⟩
      · simp only [hX i hi, ↓reduceIte, norm_zero]
        exact mul_nonneg hb0 (hd i hi).le
      · by_cases h : i ∈ D.S n
        · simpa [h] using hv i h
        · simp [h]
    | of_succ k hk ih =>
      obtain ⟨ih1, ih2⟩ := ih
      rw [D.extAt_step v hk]
      cases hp : D.piv k with
      | none =>
        have he : ∀ i, D.back k (D.extAt v (k + 1)) i = D.extAt v (k + 1) i := fun i =>
          D.back_of_ne fun x hx => by rw [hp] at hx; cases hx
        exact ⟨fun i hi => by rw [he]; exact ih1 i hi, fun i hi => by rw [he]; exact ih2 i hi⟩
      | some x =>
        have hxX := hpX k hk x hp
        have hxS := D.piv_mem k hk x hp
        have hne : ∀ i, i ≠ x → D.back k (D.extAt v (k + 1)) i = D.extAt v (k + 1) i := fun i hi =>
          D.back_of_ne fun y hy => by rw [hp] at hy; cases hy; exact hi
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · by_cases hix : i = x
          · subst hix
            rw [D.back_piv hp]
            have hden : 0 < 1 - ‖D.θ k * D.M k i i‖ := sub_pos.2 (hθ k hk i hp)
            have hdn : 1 - ‖D.θ k * D.M k i i‖ ≤ ‖1 - D.θ k * D.M k i i‖ := by
              have := norm_sub_norm_le (1 : ℂ) (D.θ k * D.M k i i)
              rwa [norm_one] at this
            set a : ι → ℝ := fun l => ‖D.M k i l‖ with ha
            -- split of the sum over the later live set
            have hs : ‖∑ l ∈ D.S (k + 1), D.M k i l * D.extAt v (k + 1) l‖ ≤
                b * (∑ l ∈ D.S k ∩ X, a l * d l - a i * d i) + ∑ l ∈ D.S k \ X, a l := by
              refine (norm_sum_le _ _).trans ?_
              rw [← Finset.sum_inter_add_sum_sdiff (D.S (k + 1)) X]
              refine add_le_add ?_ ?_
              · have h1 : ∑ l ∈ D.S (k + 1) ∩ X, ‖D.M k i l * D.extAt v (k + 1) l‖ ≤
                    ∑ l ∈ (D.S k ∩ X).erase i, b * (a l * d l) := by
                  refine (Finset.sum_le_sum fun l hl => ?_).trans
                    (Finset.sum_le_sum_of_subset_of_nonneg (s := D.S (k + 1) ∩ X) ?_ ?_)
                  · rw [norm_mul]
                    have := mul_le_mul_of_nonneg_left (ih1 l (Finset.mem_inter.1 hl).2)
                      (norm_nonneg (D.M k i l))
                    simp only [ha]; linarith
                  · intro l hl
                    obtain ⟨h3, h4⟩ := Finset.mem_inter.1 hl
                    exact Finset.mem_erase.2 ⟨fun h => hxS.2 (h ▸ h3),
                      Finset.mem_inter.2 ⟨D.anti k hk h3, h4⟩⟩
                  · intro l hl _
                    exact mul_nonneg hb0 (mul_nonneg (norm_nonneg _)
                      (hd l (Finset.mem_inter.1 (Finset.mem_of_mem_erase hl)).2).le)
                refine h1.trans (le_of_eq ?_)
                rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_inter.2 ⟨hxS.1, hxX⟩)]
                ring
              · refine (Finset.sum_le_sum fun l hl => ?_).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.sdiff_subset_sdiff (D.anti k hk) (Finset.Subset.refl X))
                    fun l _ _ => norm_nonneg _)
                rw [norm_mul]
                exact mul_le_of_le_one_right (norm_nonneg _) (ih2 l (Finset.mem_sdiff.1 hl).2)
            have h1 := hbit k hk i hp
            have h2 := hres k hk i hp
            have hdi := hd i hi
            have h5 := mul_le_mul_of_nonneg_left hs (norm_nonneg (D.θ k))
            have h6 : ‖D.θ k‖ * a i = ‖D.θ k * D.M k i i‖ := (norm_mul _ _).symm
            have h7 : ‖D.θ k‖ * ‖∑ l ∈ D.S (k + 1), D.M k i l * D.extAt v (k + 1) l‖ ≤
                b * d i * (1 - ‖D.θ k * D.M k i i‖) := by
              have h8 := mul_le_mul_of_nonneg_left h1 hb0
              have h9 := mul_le_mul_of_nonneg_right hb hdi.le
              rw [← h6]
              calc _ ≤ _ := h5
                _ = b * (‖D.θ k‖ * ∑ l ∈ D.S k ∩ X, a l * d l) - b * d i * (‖D.θ k‖ * a i) +
                    ‖D.θ k‖ * ∑ l ∈ D.S k \ X, a l := by ring
                _ ≤ b * (ρ * d i) - b * d i * (‖D.θ k‖ * a i) + (1 - ρ) * b * d i := by
                    have := h2.trans h9
                    linarith
                _ = _ := by ring
            unfold pivVal
            rw [norm_mul, norm_div, div_mul_eq_mul_div, div_le_iff₀ (hden.trans_le hdn)]
            exact h7.trans (mul_le_mul_of_nonneg_left hdn (mul_nonneg hb0 hdi.le))
          · rw [hne i hix]; exact ih1 i hi
        · rw [hne i fun h => hi (h ▸ hxX)]; exact ih2 i hi
  exact key 0 (Nat.zero_le n)

end SweepData

end

end Anderson3D.AugSweep
