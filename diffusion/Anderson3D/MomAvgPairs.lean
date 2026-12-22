import Anderson3D.MsdPerc
import Anderson3D.MomRunDens
import Anderson3D.PrefixGreenShape

/-!
# Step 27: from two fixed sets to all distant pairs

* `pair_avg`: the bad events of the seeds cost a factor `2` for each pair, before the restriction to the good samples. The rest
  is paid with the mass of a row.
* `colour_avg`: random colours of the cells separate two distant sites with a fixed probability.
* `exists_cells`: cells of the torus at scale `ρ`.
* `cut_exists`: a Lipschitz function which separates the neighbourhoods of the red and of the white sites.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open Finset
open scoped BigOperators

noncomputable section

section Pairs

open Classical

variable {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]

lemma swap_pair (w : Y → ℝ) (a : Y → S → S → ℝ) : ∑ x, ∑ l, ∑ y, w y * a y x l = ∑ y, w y * ∑ x, ∑ l, a y x l := by
  simp only [mul_sum]
  rw [sum_comm]
  rw [sum_congr rfl fun l (_ : l ∈ univ) => sum_comm (s := univ) (t := univ) (f := fun x y => w y * a y x l), sum_comm]
  exact sum_congr rfl fun y _ => sum_comm

lemma swap_row (b : X → Y → ℝ) (a : X → Y → S → ℝ) (κ : ℝ) :
    ∑ η, ∑ y, b η y * (2 * ∑ x, a η y x * κ) = 2 * ∑ x, (∑ η, ∑ y, b η y * a η y x) * κ := by
  simp only [mul_sum, sum_mul]
  rw [sum_comm (s := (univ : Finset S))]
  refine sum_congr rfl fun η _ => ?_
  rw [sum_comm (s := (univ : Finset S))]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

/-- **The bad events of the seeds cost a factor `2`.** `Fb` reads the seeds only and `g` the signs only. -/
theorem pair_avg {p : X → ℝ} {w : Y → ℝ} (hp : ∀ η, 0 ≤ p η) (hw : ∀ y, 0 ≤ w y) (hw1 : ∑ y, w y = 1) {g : X → S → S → ℝ}
    (g0 : ∀ η x l, 0 ≤ g η x l) (gs : ∀ η x l, g η x l = g η l x) {κ ν : ℝ} (hκ : 0 ≤ κ) (gr : ∀ η x, ∑ l, g η x l ≤ κ)
    {fr : S → S → Prop} {Fb : Y → S → Prop} {Nb : X → Y → S → Prop} {Good : X → Y → Prop} {Fi : X → Y → S → Prop}
    (hFb : ∀ x, ∑ y, w y * (if Fb y x then 1 else 0) ≤ 1 / 4)
    (hNb : ∀ x, ∑ η, ∑ y, p η * w y * (if Nb η y x then 1 else 0) ≤ ν)
    (hGd : ∑ η, ∑ y, p η * w y * (if Good η y then 0 else 1) ≤ ν)
    (hFi : ∀ η y x, Good η y → ¬ Fb y x → ¬ Nb η y x → Fi η y x) :
    ∑ η, p η * ∑ x, ∑ l, (if fr x l then g η x l else 0) ≤
      2 * (∑ η, ∑ y, p η * w y * (if Good η y then ∑ x, ∑ l, (if fr x l ∧ Fi η y x ∧ Fi η y l then g η x l else 0) else 0) +
        3 * κ * ν * Fintype.card S) := by
  have hN : (0 : ℝ) ≤ Fintype.card S := Nat.cast_nonneg _
  -- one pair
  have h1 : ∀ η x l, (if fr x l then g η x l else 0) ≤ 2 * ∑ y, w y * (if ¬ Fb y x ∧ ¬ Fb y l then (if fr x l then g η x l else 0) else 0) := by
    intro η x l
    set v := (if fr x l then g η x l else 0) with hv
    have hv0 : 0 ≤ v := by rw [hv]; split_ifs; exacts [g0 _ _ _, le_rfl]
    have h2 : (1 : ℝ) / 2 ≤ ∑ y, w y * (if ¬ Fb y x ∧ ¬ Fb y l then 1 else 0) := by
      have h3 : ∑ y, w y - ∑ y, w y * (if Fb y x then 1 else 0) - ∑ y, w y * (if Fb y l then 1 else 0) ≤
          ∑ y, w y * (if ¬ Fb y x ∧ ¬ Fb y l then 1 else 0) := by
        rw [← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_le_sum fun y _ => ?_
        have := hw y
        by_cases a : Fb y x <;> by_cases b : Fb y l <;> (simp [a, b]; try linarith)
      linarith [hFb x, hFb l]
    have h4 : ∑ y, w y * (if ¬ Fb y x ∧ ¬ Fb y l then v else 0) = (∑ y, w y * (if ¬ Fb y x ∧ ¬ Fb y l then 1 else 0)) * v := by
      rw [sum_mul]
      refine sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    rw [h4]; nlinarith
  have h5 : ∀ η y x l, (if ¬ Fb y x ∧ ¬ Fb y l then (if fr x l then g η x l else 0) else 0) ≤
      (if Good η y then (if fr x l ∧ Fi η y x ∧ Fi η y l then g η x l else 0) else 0) + (if Good η y then 0 else 1) * g η x l +
        (if Nb η y x then 1 else 0) * g η x l + (if Nb η y l then 1 else 0) * g η l x := by
    intro η y x l
    have a0 := g0 η x l
    rw [← gs η x l]
    by_cases c1 : ¬ Fb y x ∧ ¬ Fb y l
    · rw [ite_eq_left c1]
      by_cases c2 : fr x l
      · rw [ite_eq_left c2]
        by_cases c3 : Good η y
        · by_cases c4 : Nb η y x
          · simp only [c3, c4, ↓reduceIte]
            split_ifs <;> linarith
          · by_cases c5 : Nb η y l
            · simp only [c3, c5, ↓reduceIte]
              split_ifs <;> linarith
            · have h6 := hFi η y x c3 c1.1 c4
              have h7 := hFi η y l c3 c1.2 c5
              simp [c2, c3, c4, c5, h6, h7]
        · simp only [c3, ↓reduceIte]
          split_ifs <;> linarith
      · rw [ite_eq_right c2]
        split_ifs <;> linarith
    · rw [ite_eq_right c1]
      split_ifs <;> linarith
  have hrow : ∀ η, ∑ x, ∑ l, g η x l ≤ κ * Fintype.card S := fun η => by
    refine (sum_le_sum fun x _ => gr η x).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, mul_comm]; rfl
  have h8 : ∀ η y, ∑ x, ∑ l, (if ¬ Fb y x ∧ ¬ Fb y l then (if fr x l then g η x l else 0) else 0) ≤
      (if Good η y then ∑ x, ∑ l, (if fr x l ∧ Fi η y x ∧ Fi η y l then g η x l else 0) else 0) +
        (if Good η y then 0 else 1) * (κ * Fintype.card S) + 2 * ∑ x, (if Nb η y x then 1 else 0) * κ := by
    intro η y
    refine (sum_le_sum fun x _ => sum_le_sum fun l _ => h5 η y x l).trans ?_
    simp only [sum_add_distrib]
    have b1 : ∑ x, ∑ l, (if Good η y then (if fr x l ∧ Fi η y x ∧ Fi η y l then g η x l else 0) else 0) =
        (if Good η y then ∑ x, ∑ l, (if fr x l ∧ Fi η y x ∧ Fi η y l then g η x l else 0) else 0) := by
      split_ifs <;> simp
    have b2 : ∑ x, ∑ l, (if Good η y then 0 else 1) * g η x l ≤ (if Good η y then 0 else 1) * (κ * Fintype.card S) := by
      simp only [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hrow η) (by split_ifs <;> norm_num)
    have b3 : ∑ x, ∑ l, (if Nb η y x then 1 else 0) * g η x l ≤ ∑ x, (if Nb η y x then 1 else 0) * κ := by
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (gr η x) (by split_ifs <;> norm_num)
    have b4 : ∑ x, ∑ l, (if Nb η y l then 1 else 0) * g η l x ≤ ∑ x, (if Nb η y x then 1 else 0) * κ := by
      rw [sum_comm]; exact b3
    rw [b1]; linarith
  have h9 : ∑ η, p η * ∑ x, ∑ l, (if fr x l then g η x l else 0) ≤
      2 * ∑ η, ∑ y, p η * w y * ∑ x, ∑ l, (if ¬ Fb y x ∧ ¬ Fb y l then (if fr x l then g η x l else 0) else 0) := by
    rw [mul_sum]
    refine sum_le_sum fun η _ => ?_
    have c1 : ∑ x, ∑ l, (if fr x l then g η x l else 0) ≤
        2 * ∑ y, w y * ∑ x, ∑ l, (if ¬ Fb y x ∧ ¬ Fb y l then (if fr x l then g η x l else 0) else 0) := by
      refine (sum_le_sum fun x _ => sum_le_sum fun l _ => h1 η x l).trans (le_of_eq ?_)
      simp only [← mul_sum]
      rw [swap_pair]
    refine (mul_le_mul_of_nonneg_left c1 (hp η)).trans (le_of_eq ?_)
    simp only [mul_sum]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => sum_congr rfl fun l _ => by ring
  refine h9.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (sum_le_sum fun η _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h8 η y) (mul_nonneg (hp η) (hw y))).trans ?_
  simp only [mul_add, sum_add_distrib]
  have d1 : ∑ η, ∑ y, p η * w y * ((if Good η y then 0 else 1) * (κ * Fintype.card S)) ≤ ν * (κ * Fintype.card S) := by
    simp only [← mul_assoc, ← sum_mul]
    simp only [mul_assoc _ κ]
    exact mul_le_mul_of_nonneg_right hGd (by positivity)
  have d2 : ∑ η, ∑ y, p η * w y * (2 * ∑ x, (if Nb η y x then 1 else 0) * κ) ≤ 2 * (Fintype.card S * (ν * κ)) := by
    have e : ∑ η, ∑ y, p η * w y * (2 * ∑ x, (if Nb η y x then 1 else 0) * κ) =
        2 * ∑ x, (∑ η, ∑ y, p η * w y * (if Nb η y x then 1 else 0)) * κ := by
      exact swap_row _ _ κ
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hNb x) hκ).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul]; rfl
  linarith

end Pairs

/-! ### Colours -/

section Colour

open Classical

variable {S β : Type*} [Fintype S] [DecidableEq S] [Fintype β] [DecidableEq β]

/-- Sites whose cells are all red. -/
def redS (nb : S → Finset β) (c : β → Bool) : Finset S := univ.filter fun x => ∀ b ∈ nb x, c b = true

/-- Sites whose cells are all white. -/
def whiteS (nb : S → Finset β) (c : β → Bool) : Finset S := univ.filter fun x => ∀ b ∈ nb x, c b = false

lemma mem_redS {nb : S → Finset β} {c : β → Bool} {x : S} : x ∈ redS nb c ↔ ∀ b ∈ nb x, c b = true := by simp [redS]

lemma mem_whiteS {nb : S → Finset β} {c : β → Bool} {x : S} : x ∈ whiteS nb c ↔ ∀ b ∈ nb x, c b = false := by simp [whiteS]

lemma colour_count {A B : Finset β} {M : ℕ} (hA : A.card ≤ M) (hB : B.card ≤ M) (hd : Disjoint A B) :
    (2 : ℝ) ^ Fintype.card β ≤ 4 ^ M * ∑ c : β → Bool, (if (∀ b ∈ A, c b = true) ∧ (∀ b ∈ B, c b = false) then (1 : ℝ) else 0) := by
  set t : β → Finset Bool := fun b => if b ∈ A then {true} else if b ∈ B then {false} else univ with ht
  have e : (univ.filter fun c : β → Bool => (∀ b ∈ A, c b = true) ∧ (∀ b ∈ B, c b = false)) = Fintype.piFinset t := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, ht]
    constructor
    · rintro ⟨h1, h2⟩ b
      by_cases a1 : b ∈ A
      · simp [a1, h1 b a1]
      · by_cases a2 : b ∈ B
        · simp [a1, a2, h2 b a2]
        · simp [a1, a2]
    · intro h
      refine ⟨fun b hb => ?_, fun b hb => ?_⟩
      · have := h b; rw [ite_eq_left hb] at this; exact mem_singleton.1 this
      · have := h b
        rw [ite_eq_right (disjoint_right.1 hd hb), ite_eq_left hb] at this; exact mem_singleton.1 this
  rw [sum_boole, e, Fintype.card_piFinset]
  have h1 : ∀ b, (2 : ℝ) = ((t b).card : ℝ) * (if b ∈ A ∪ B then 2 else 1) := fun b => by
    simp only [ht, mem_union]
    by_cases a1 : b ∈ A
    · simp [a1]
    · by_cases a2 : b ∈ B <;> simp [a1, a2]
  have h2 : (2 : ℝ) ^ Fintype.card β = (∏ b, ((t b).card : ℝ)) * 2 ^ (A ∪ B).card := by
    calc (2 : ℝ) ^ Fintype.card β = ∏ _b : β, (2 : ℝ) := by rw [prod_const]; rfl
      _ = ∏ b, ((t b).card : ℝ) * (if b ∈ A ∪ B then 2 else 1) := prod_congr rfl fun b _ => h1 b
      _ = _ := by rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]
  rw [h2]; push_cast; rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun b _ => Nat.cast_nonneg _)
  have h3 : (A ∪ B).card ≤ 2 * M := (card_union_le A B).trans (by omega)
  calc (2 : ℝ) ^ (A ∪ B).card ≤ 2 ^ (2 * M) := pow_le_pow_right₀ (by norm_num) h3
    _ = 4 ^ M := by rw [pow_mul]; norm_num

/-- **All distant pairs from an average over colours.** -/
theorem colour_avg {nb : S → Finset β} {M : ℕ} (hM : ∀ x, (nb x).card ≤ M) {fr : S → S → Prop} (hfr : ∀ x l, fr x l → Disjoint (nb x) (nb l))
    {h : S → S → ℝ} (h0 : ∀ x l, 0 ≤ h x l) :
    ∑ x, ∑ l, (if fr x l then h x l else 0) ≤
      4 ^ M * (((2 : ℝ) ^ Fintype.card β)⁻¹ * ∑ c : β → Bool, ∑ x ∈ redS nb c, ∑ l ∈ whiteS nb c, h x l) := by
  have h2 : (0 : ℝ) < 2 ^ Fintype.card β := by positivity
  have h1 : ∀ x l, (if fr x l then h x l else 0) ≤ 4 ^ M * (((2 : ℝ) ^ Fintype.card β)⁻¹ *
      ∑ c : β → Bool, (if x ∈ redS nb c ∧ l ∈ whiteS nb c then h x l else 0)) := fun x l => by
    have h3 : 0 ≤ ∑ c : β → Bool, (if x ∈ redS nb c ∧ l ∈ whiteS nb c then h x l else 0) :=
      sum_nonneg fun c _ => by split_ifs; exacts [h0 x l, le_rfl]
    split_ifs with hf
    · have h4 := colour_count (hM x) (hM l) (hfr x l hf)
      have e : ∑ c : β → Bool, (if x ∈ redS nb c ∧ l ∈ whiteS nb c then h x l else 0) =
          (∑ c : β → Bool, (if (∀ b ∈ nb x, c b = true) ∧ (∀ b ∈ nb l, c b = false) then (1 : ℝ) else 0)) * h x l := by
        rw [sum_mul]
        refine sum_congr rfl fun c _ => ?_
        simp only [redS, whiteS, mem_filter, mem_univ, true_and]
        split_ifs <;> simp
      rw [e]
      have h5 := mul_le_mul_of_nonneg_right h4 (h0 x l)
      calc h x l = (2 ^ Fintype.card β)⁻¹ * (2 ^ Fintype.card β * h x l) := by rw [← mul_assoc, inv_mul_cancel₀ h2.ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = _ := by ring
    · positivity
  refine (sum_le_sum fun x _ => sum_le_sum fun l _ => h1 x l).trans (le_of_eq ?_)
  simp only [← mul_sum]
  congr 2
  have e : ∀ c : β → Bool, ∑ x ∈ redS nb c, ∑ l ∈ whiteS nb c, h x l =
      ∑ x, ∑ l, (if x ∈ redS nb c ∧ l ∈ whiteS nb c then h x l else 0) := fun c => by
    rw [show redS nb c = univ.filter fun x => x ∈ redS nb c by simp, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ redS nb c
    · rw [ite_eq_left (by simpa using hx)]
      rw [show whiteS nb c = univ.filter fun x => x ∈ whiteS nb c by simp, sum_filter]
      exact sum_congr rfl fun l _ => by simp [hx]
    · simp [hx]
  rw [sum_congr rfl fun c _ => e c]
  have := swap_pair (Y := β → Bool) (S := S) (fun _ => 1) (fun c x l => if x ∈ redS nb c ∧ l ∈ whiteS nb c then h x l else 0)
  simpa only [one_mul] using this

/-- The constant of the colours, for `1728` cells. -/
def colC : ℝ := 4 ^ 1728

lemma colC_pos : 0 < colC := by unfold colC; positivity

theorem colour_avg' {nb : S → Finset β} (hM : ∀ x, (nb x).card ≤ 1728) {fr : S → S → Prop} (hfr : ∀ x l, fr x l → Disjoint (nb x) (nb l))
    {h : S → S → ℝ} (h0 : ∀ x l, 0 ≤ h x l) :
    ∑ x, ∑ l, (if fr x l then h x l else 0) ≤
      colC * (((2 : ℝ) ^ Fintype.card β)⁻¹ * ∑ c : β → Bool, ∑ x ∈ redS nb c, ∑ l ∈ whiteS nb c, h x l) :=
  colour_avg hM hfr h0

end Colour

/-! ### Cells -/

section Cells

variable {S : Type*} [Fintype S] [DecidableEq S] (G : Geo S)

/-- **Cells from a maximal separated set.** -/
theorem exists_cells {ρ M : ℕ} (hpack : ∀ A : Finset S, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ρ < G.d a b) →
      ∀ x, (A.filter fun b => G.d x b ≤ 2 * ρ).card ≤ M) :
    ∃ nb : S → Finset S, (∀ x, (nb x).card ≤ M) ∧ (∀ x l, G.d x l ≤ ρ → ¬ Disjoint (nb x) (nb l)) ∧
      ∀ x l, 4 * ρ < G.d x l → Disjoint (nb x) (nb l) := by
  classical
  obtain ⟨A, hA, hmax⟩ := exists_max_image (univ.filter fun A : Finset S => ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ρ < G.d a b) card
    ⟨∅, by simp⟩
  have hsep := (mem_filter.1 hA).2
  have hcov : ∀ x, ∃ a ∈ A, G.d x a ≤ ρ := fun x => by
    by_contra hcon
    push Not at hcon
    have hx : x ∉ A := fun h => by have := hcon x h; rw [G.self] at this; omega
    have h1 := hmax (insert x A) (mem_filter.2 ⟨mem_univ _, fun a ha b hb hab => by
      rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
      · exact absurd rfl hab
      · exact hcon b hb'
      · rw [G.symm]; exact hcon a ha'
      · exact hsep a ha' b hb' hab⟩)
    rw [card_insert_of_notMem hx] at h1; omega
  refine ⟨fun x => A.filter fun b => G.d x b ≤ 2 * ρ, hpack A hsep, fun x l h hd => ?_, fun x l h => ?_⟩
  · obtain ⟨a, ha, h1⟩ := hcov x
    have h2 := G.tri l x a
    rw [G.symm l x] at h2
    exact disjoint_left.1 hd (mem_filter.2 ⟨ha, by omega⟩) (mem_filter.2 ⟨ha, by omega⟩)
  · refine disjoint_left.2 fun a h1 h2 => ?_
    have h3 := (mem_filter.1 h1).2
    have h4 := (mem_filter.1 h2).2
    have h5 := G.tri x a l
    rw [G.symm a l] at h5; omega

/-- **The cut between two sets.** If `I`, `J` are the points at distance at most `w` of `X₁`, `X₂` and these sets have distance
more than `ρ ≥ 4 w`, there is a function with slope `2 / ρ` which is `≤ 0` on `I` and `> 1` on `J`. -/
theorem cut_exists {X₁ X₂ : Finset S} {ρ w : ℕ} (hρ : 1 ≤ ρ) (hw : 4 * w ≤ ρ) (hX : ∀ x ∈ X₁, ∀ l ∈ X₂, ρ < G.d x l) :
    ∃ Δ : S → ℝ, (∀ a b, |Δ a - Δ b| ≤ 2 / ρ * G.d a b) ∧ (∀ b, (∃ x ∈ X₁, G.d x b ≤ w) → Δ b ≤ 0) ∧
      ∀ b, (∃ l ∈ X₂, G.d l b ≤ w) → 1 < Δ b := by
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  rcases X₁.eq_empty_or_nonempty with h | h
  · refine ⟨fun _ => 2, fun a b => by simp; positivity, fun b ⟨x, hx, _⟩ => by simp [h] at hx, fun b _ => by norm_num⟩
  · set D : S → ℕ := fun a => X₁.inf' h fun x => G.d x a with hD
    have h1 : ∀ a b, D a ≤ D b + G.d a b := fun a b => by
      obtain ⟨x, hx, e⟩ := exists_mem_eq_inf' h fun x => G.d x b
      have h2 : D a ≤ G.d x a := inf'_le (fun x => G.d x a) hx
      have h3 := G.tri x b a
      rw [G.symm b a] at h3
      have h4 : D b = G.d x b := e
      omega
    refine ⟨fun a => 2 / ρ * D a - 1 / 2, fun a b => ?_, fun b ⟨x, hx, h2⟩ => ?_, fun b ⟨l, hl, h2⟩ => ?_⟩
    · have e : 2 / (ρ : ℝ) * D a - 1 / 2 - (2 / ρ * D b - 1 / 2) = 2 / ρ * ((D a : ℝ) - D b) := by ring
      rw [e, abs_mul, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (by positivity)
      · have := h1 b a; rw [G.symm b a] at this
        have h3 : (D b : ℝ) ≤ D a + G.d a b := by exact_mod_cast this
        linarith
      · have h3 : (D a : ℝ) ≤ D b + G.d a b := by exact_mod_cast h1 a b
        linarith
    · have h3 : D b ≤ G.d x b := inf'_le (fun x => G.d x b) hx
      have h4 : 4 * (D b : ℝ) ≤ ρ := by exact_mod_cast (by omega : 4 * D b ≤ ρ)
      have h5 : 2 / (ρ : ℝ) * D b ≤ 1 / 2 := by rw [div_mul_eq_mul_div, div_le_iff₀ hρ0]; linarith
      change 2 / (ρ : ℝ) * D b - 1 / 2 ≤ 0
      linarith
    · obtain ⟨x, hx, e⟩ := exists_mem_eq_inf' h fun x => G.d x l
      have h3 : D l = G.d x l := e
      have h4 := hX x hx l hl
      have h5 := h1 l b
      have h6 : 3 * (ρ : ℝ) < 4 * D b := by exact_mod_cast (by omega : 3 * ρ < 4 * D b)
      have h7 : 3 / 2 < 2 / (ρ : ℝ) * D b := by rw [div_mul_eq_mul_div, lt_div_iff₀ hρ0]; linarith
      change 1 < 2 / (ρ : ℝ) * D b - 1 / 2
      linarith

end Cells

/-- **Packing on the torus.** -/
theorem torus_pack (L : ℕ) [NeZero L] {ρ : ℕ} (A : Finset (Torus3D L))
    (hA : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ρ < ResetGeom.torusL1Dist L a b) (x : Torus3D L) :
    (A.filter fun b => ResetGeom.torusL1Dist L x b ≤ 2 * ρ).card ≤ 1728 := by
  classical
  set s := ρ / 3 + 1 with hs
  set x' : Torus3D L := fun i => x i - ((2 * ρ : ℕ) : ZMod L) with hx'
  have hex : ∀ b : Torus3D L, ResetGeom.torusL1Dist L x b ≤ 2 * ρ → ∃ c : Fin 3 → ℕ, (∀ i, c i ≤ 4 * ρ) ∧ b = x' + MomRun.castV L c := by
    intro b hb
    have h1 : ∀ i, ∃ k : ℤ, k.natAbs ≤ 2 * ρ ∧ b i = x i + (k : ZMod L) := fun i =>
      PrefixGreen.exists_int_of_dist ((single_le_sum (f := fun i => ResetGeom.zmodDist (x i) (b i)) (fun _ _ => Nat.zero_le _)
        (mem_univ i)).trans hb)
    choose k h2 h3 using h1
    refine ⟨fun i => (k i + 2 * ρ).toNat, fun i => by have := h2 i; dsimp only; omega, funext fun i => ?_⟩
    have h4 := h2 i
    have h5 : (((k i + 2 * ρ).toNat : ℕ) : ZMod L) = ((k i + 2 * ρ : ℤ) : ZMod L) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    change b i = x i - ((2 * ρ : ℕ) : ZMod L) + (((k i + 2 * ρ).toNat : ℕ) : ZMod L)
    rw [h3 i, h5]; push_cast; ring
  choose! c h1 h2 using hex
  have h3 : ((A.filter fun b => ResetGeom.torusL1Dist L x b ≤ 2 * ρ).image fun b i => c b i / s) ⊆ MomRun.box 12 := fun v hv => by
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hv
    rw [MomRun.mem_box]
    intro i
    have h4 := h1 b (mem_filter.1 hb).2 i
    exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  have h4 := card_le_card h3
  rw [card_image_of_injOn, MomRun.card_box] at h4
  · exact h4.trans (by norm_num)
  · intro a ha b hb hab
    have ha' := mem_filter.1 (mem_coe.1 ha)
    have hb' := mem_filter.1 (mem_coe.1 hb)
    by_contra hne
    have h5 := hA a ha'.1 b hb'.1 hne
    have h6 := MomRun.cell_dist x' (s := s) (by omega) (c := c a) (d := c b) fun i => congrFun hab i
    rw [← h2 a ha'.2, ← h2 b hb'.2] at h6
    omega

end

end Anderson3D.Msd
