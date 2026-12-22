import Anderson3D.HeatScores
namespace Anderson3D.HeatScores
open AndersonTools AndersonTools.Traces
open scoped Matrix ComplexOrder
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
omit [DecidableEq Ω] in
/-- Shrinking both parameters by at most the factor `r` raises a score at most by `1 / r`. -/
theorem rowScore_le_div {R B : Type*} [Fintype R] [Fintype B] [DecidableEq B]
    (X : Matrix R B ℂ) (P : Matrix Ω B ℂ) {β₁ β₂ α₁ α₂ r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hβ : r * β₂ ≤ β₁) (hα : r * α₂ ≤ α₁)
    (hM₁ : (regMat X P β₁ α₁).PosDef) (hM₂ : (regMat X P β₂ α₂).PosDef) (i : R) :
    rowScore X P β₁ α₁ hM₁ i ≤ rowScore X P β₂ α₂ hM₂ i / r := by
  have h2 := (rowScore_variational_and_mono X P β₂ α₂ hM₂ i).1
  obtain ⟨v₀, hnum, hden⟩ := (rowScore_variational_and_mono X P β₁ α₁ hM₁ i).2
  set a := rowScore X P β₁ α₁ hM₁ i
  set b := rowScore X P β₂ α₂ hM₂ i
  have ha : 0 ≤ a := vecNormSq_nonneg _
  have hb : 0 ≤ b := vecNormSq_nonneg _
  have hden_le : r * (vecNormSq (X *ᵥ v₀) + β₂ * vecNormSq v₀ + α₂ * vecNormSq (P *ᵥ v₀)) ≤ a := by
    rw [← hden]
    nlinarith [mul_le_mul_of_nonneg_right hβ (vecNormSq_nonneg v₀),
      mul_le_mul_of_nonneg_right hα (vecNormSq_nonneg (P *ᵥ v₀)),
      mul_le_mul_of_nonneg_right hr1 (vecNormSq_nonneg (X *ᵥ v₀))]
  have hstep := h2 v₀
  rw [hnum] at hstep
  rw [le_div_iff₀ hr]
  have h3 : r * a ^ 2 ≤ b * a := by
    calc r * a ^ 2 ≤ r * (b * _) := mul_le_mul_of_nonneg_left hstep hr.le
      _ = b * (r * _) := by ring
      _ ≤ b * a := mul_le_mul_of_nonneg_left hden_le hb
  rcases ha.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact hb
  · nlinarith
section RidgeGrid

variable {α : Type*} (g : ℝ → ℝ → Option α) (β τ τn : ℝ)

/-- First grid point `((19/20)^k β, τ)`, else first `(0, max ((19/20)^j τ) τn)`, at which `g` gives a value. -/
noncomputable def ridgeOf : Option (ℝ × ℝ × α) :=
  open Classical in
  if h1 : ∃ k : ℕ, (g ((19 / 20 : ℝ) ^ k * β) τ).isSome then
    (g ((19 / 20 : ℝ) ^ Nat.find h1 * β) τ).map fun x => ((19 / 20 : ℝ) ^ Nat.find h1 * β, τ, x)
  else if h2 : ∃ j : ℕ, (g 0 (max ((19 / 20 : ℝ) ^ j * τ) τn)).isSome then
    (g 0 (max ((19 / 20 : ℝ) ^ Nat.find h2 * τ) τn)).map
      fun x => (0, max ((19 / 20 : ℝ) ^ Nat.find h2 * τ) τn, x)
  else none

private lemma eq_none_of_not_isSome {o : Option α} (h : ¬ o.isSome) : o = none := by
  cases o with
  | none => rfl
  | some _ => exact absurd rfl h

/-- What the grid search returns. -/
lemma ridgeOf_cases :
    (∃ p, ridgeOf g β τ τn = some p ∧ g p.1 p.2.1 = some p.2.2 ∧
      ((∃ k : ℕ, p.1 = (19 / 20 : ℝ) ^ k * β ∧ p.2.1 = τ ∧
          ∀ m < k, g ((19 / 20 : ℝ) ^ m * β) τ = none) ∨
        ((∀ k : ℕ, g ((19 / 20 : ℝ) ^ k * β) τ = none) ∧
          ∃ j : ℕ, p.1 = 0 ∧ p.2.1 = max ((19 / 20 : ℝ) ^ j * τ) τn ∧
            ∀ m < j, g 0 (max ((19 / 20 : ℝ) ^ m * τ) τn) = none))) ∨
    (ridgeOf g β τ τn = none ∧ (∀ k : ℕ, g ((19 / 20 : ℝ) ^ k * β) τ = none) ∧
      ∀ j : ℕ, g 0 (max ((19 / 20 : ℝ) ^ j * τ) τn) = none) := by
  classical
  unfold ridgeOf
  by_cases h1 : ∃ k : ℕ, (g ((19 / 20 : ℝ) ^ k * β) τ).isSome
  · left
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (Nat.find_spec h1)
    refine ⟨((19 / 20 : ℝ) ^ Nat.find h1 * β, τ, x), ?_, hx, Or.inl ⟨Nat.find h1, rfl, rfl, fun m hm => ?_⟩⟩
    · rw [dite_eq_left h1, hx]; rfl
    · exact eq_none_of_not_isSome (Nat.find_min h1 hm)
  · have hno : ∀ k : ℕ, g ((19 / 20 : ℝ) ^ k * β) τ = none := fun k =>
      eq_none_of_not_isSome fun h => h1 ⟨k, h⟩
    by_cases h2 : ∃ j : ℕ, (g 0 (max ((19 / 20 : ℝ) ^ j * τ) τn)).isSome
    · left
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (Nat.find_spec h2)
      refine ⟨(0, max ((19 / 20 : ℝ) ^ Nat.find h2 * τ) τn, x), ?_, hx,
        Or.inr ⟨hno, Nat.find h2, rfl, rfl, fun m hm => ?_⟩⟩
      · rw [dite_eq_right h1, dite_eq_left h2, hx]; rfl
      · exact eq_none_of_not_isSome (Nat.find_min h2 hm)
    · right
      exact ⟨by rw [dite_eq_right h1, dite_eq_right h2], hno, fun j => eq_none_of_not_isSome fun h => h2 ⟨j, h⟩⟩

lemma ridgeOf_high {g : ℝ → ℝ → Option α} {β τ τn : ℝ} (h : (ridgeOf g β τ τn).isSome) :
    g ((ridgeOf g β τ τn).get h).1 ((ridgeOf g β τ τn).get h).2.1 = some ((ridgeOf g β τ τn).get h).2.2 := by
  rcases ridgeOf_cases g β τ τn with ⟨p, hp, hh, _⟩ | ⟨hn, _⟩
  · have e : (ridgeOf g β τ τn).get h = p := Option.get_of_eq_some h hp
    rw [e]; exact hh
  · rw [hn] at h; simp at h

end RidgeGrid

end Anderson3D.HeatScores

