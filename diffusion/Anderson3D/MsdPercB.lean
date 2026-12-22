import Anderson3D.MsdPerc

/-!
# Chains of marks: the bounds in the form in which they are used

`A` is a finite set of types of marks, `p j` a bound for the probability of a mark of type `j` and `ρ j ≥ 1` its radius.
The only input besides locality is one number, `ε = ∑ p j * ρ j ^ (β + 3)`.

* `perc_poly`: if `18522 * 1210 ^ β * ε ≤ 1` then `P(Reach x r) ≤ r ^ (-β)` for all `r ≥ 1` and all `x`.
* `re_sub_BP_DP`, `BP_prob`, `DP_prob_raw`: `Reach x r ⊆ BP x r ∪ DP x r`, where `BP` is the event of one mark of a type in `F` with radius `> √r`
  near `x`, `P(BP x r) ≤ r ^ (-b)`, and `P(DP x r) ≤ C exp (-c r ^ η')`. In the application `F` is the set of the marks read off the flips alone.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open Finset AndersonTools ResetGeom
open scoped BigOperators Classical

noncomputable section

section

variable {Co : Type*} [Fintype Co] [DecidableEq Co] {Val : Co → Type*} [∀ i, Fintype (Val i)] [∀ i, DecidableEq (Val i)]
variable {S : Type*} [Fintype S] [DecidableEq S] {G : Geo S} {cs : Co → S} {J : Type*} {M : J → S → Finset ((i : Co) → Val i)}

/-- Large marks cost a power. -/
lemma large_sum {ρ : J → ℕ} {p : J → ℝ} (hp0 : ∀ j, 0 ≤ p j) {A B : Finset J} (hB : B ⊆ A) {K : ℕ} {ε : ℝ}
    (hmom : ∑ j ∈ A, p j * (ρ j : ℝ) ^ K ≤ ε) {r : ℕ} (hr : 1 ≤ r) :
    ∑ j ∈ B.filter (fun j => r < ρ j), p j ≤ ε / (r : ℝ) ^ K := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  rw [le_div_iff₀ (by positivity), sum_mul]
  refine le_trans ?_ hmom
  refine (sum_le_sum fun j hj => ?_).trans (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hB) fun j _ _ =>
    mul_nonneg (hp0 j) (by positivity))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le (by exact_mod_cast (mem_filter.1 hj).2.le) K) (hp0 j)

/-- **Every power, from one number.** -/
theorem perc_poly (P : Replay.FiniteProductSpace Co Val) {ρ : J → ℕ} {p : J → ℝ} (hp0 : ∀ j, 0 ≤ p j) {A : Finset J}
    (hρ : ∀ j ∈ A, 1 ≤ ρ j) (hM : ∀ j ∈ A, ∀ v, dependsOnlyOn (coB G cs v (ρ j)) (M j v))
    (hp : ∀ j ∈ A, ∀ v, P.eventProb (M j v) ≤ p j) {β : ℕ} (hβ : 10 ≤ β) {ε : ℝ} (hε : 18522 * 1210 ^ β * ε ≤ 1)
    (hmom : ∑ j ∈ A, p j * (ρ j : ℝ) ^ (β + 3) ≤ ε) (r : ℕ) (hr1 : 1 ≤ r) (x : S) :
    P.eventProb (RE G M A x r) ≤ 1 / (r : ℝ) ^ β := by
  refine reach_poly P hp0 hM hp hβ hε ((sum_le_sum fun j hj => ?_).trans hmom) (fun r hr => large_sum hp0 (Subset.refl A) hmom hr) r hr1 x
  exact le_mul_of_one_le_right (hp0 j) (one_le_pow₀ (by exact_mod_cast hρ j hj))

variable (G M) in
/-- One large mark of a type in `F` near `x`. -/
def BP (ρ : J → ℕ) (F : Finset J) (x : S) (r : ℕ) : Finset ((i : Co) → Val i) :=
  Near G M (F.filter fun j => Nat.sqrt r < ρ j) x (r + 4)

variable (G M) in
/-- One large mark of a type in `N` near `x`, or a chain of small marks of any type. -/
def DP (ρ : J → ℕ) (A N : Finset J) (x : S) (r : ℕ) : Finset ((i : Co) → Val i) :=
  Near G M (N.filter fun j => Nat.sqrt r < ρ j) x (r + 4) ∪ RE G M (A.filter fun j => ρ j ≤ Nat.sqrt r) x r

lemma re_sub_BP_DP (ρ : J → ℕ) (F N : Finset J) (x : S) (r : ℕ) :
    RE G M (F ∪ N) x r ⊆ BP G M ρ F x r ∪ DP G M ρ (F ∪ N) N x r := by
  intro ω hω
  rcases mem_union.1 (re_split (F ∪ N) ((F ∪ N).filter fun j => ρ j ≤ Nat.sqrt r) x r hω) with h | h
  · exact mem_union_right _ (mem_union_right _ h)
  · simp only [Near, mem_biUnion, mem_filter, mem_univ, true_and, mem_sdiff, mem_union, not_and, not_le] at h
    obtain ⟨v, hv, j, ⟨hj, hl⟩, hm⟩ := h
    rcases hj with hj | hj
    · refine mem_union_left _ ?_
      simp only [BP, Near, mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨v, hv, j, ⟨hj, hl (Or.inl hj)⟩, hm⟩
    · refine mem_union_right _ (mem_union_left _ ?_)
      simp only [Near, mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨v, hv, j, ⟨hj, hl (Or.inr hj)⟩, hm⟩

lemma re_sub_BP_DP' (ρ : J → ℕ) {A F N : Finset J} (hA : ∀ j, j ∈ A ↔ j ∈ F ∨ j ∈ N) (x : S) (r : ℕ)
    (ω : (i : Co) → Val i) (h : ω ∈ RE G M A x r) : ω ∈ BP G M ρ F x r ∨ ω ∈ DP G M ρ A N x r := by
  have e : A = F ∪ N := by ext j; rw [hA, mem_union]
  subst e
  exact mem_union.1 (re_sub_BP_DP ρ F N x r h)

lemma sqrt_facts {r : ℕ} (hr : 1 ≤ r) : 1 ≤ Nat.sqrt r ∧ (r : ℝ) ≤ 4 * (Nat.sqrt r : ℝ) ^ 2 := by
  have h1 : 1 ≤ Nat.sqrt r := Nat.le_sqrt.2 (by omega)
  refine ⟨h1, ?_⟩
  have h2 : r ≤ 4 * Nat.sqrt r ^ 2 := by
    have := Nat.lt_succ_sqrt r
    simp only [Nat.succ_eq_add_one] at this
    nlinarith
  exact_mod_cast h2

/-- **The flip-only event has a power as small as we like.** -/
theorem BP_prob (P : Replay.FiniteProductSpace Co Val) {ρ : J → ℕ} {p : J → ℝ} (hp0 : ∀ j, 0 ≤ p j) {F A : Finset J}
    (hFA : F ⊆ A) (hp : ∀ j ∈ A, ∀ v, P.eventProb (M j v) ≤ p j) {b : ℕ} {ε : ℝ}
    (hε : 18522 * 1210 ^ (2 * b + 3) * ε ≤ 1) (hmom : ∑ j ∈ A, p j * (ρ j : ℝ) ^ (2 * b + 3 + 3) ≤ ε)
    (r : ℕ) (hr1 : 1 ≤ r) (x : S) : P.eventProb (BP G M ρ F x r) ≤ 1 / (r : ℝ) ^ b := by
  have hε0 : 0 ≤ ε := (sum_nonneg fun j _ => mul_nonneg (hp0 j) (by positivity)).trans hmom
  obtain ⟨h1, h2⟩ := sqrt_facts hr1
  set h := Nat.sqrt r with hh
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hh0 : (0 : ℝ) < h := by exact_mod_cast h1
  have a1 := near_prob (G := G) P hp0 (F.filter fun j => h < ρ j) (fun j hj => hp j (hFA (mem_filter.1 hj).1)) x (r + 4)
  have a2 := large_sum hp0 hFA hmom h1
  have a3 : ((2 * (r + 4) + 1 : ℕ) : ℝ) ^ 3 ≤ 1331 * (r : ℝ) ^ 3 := by
    have : ((2 * (r + 4) + 1 : ℕ) : ℝ) ≤ 11 * r := by push_cast; linarith
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) this 3).trans (le_of_eq (by ring))
  refine (a1.trans (mul_le_mul a3 a2 (sum_nonneg fun j _ => hp0 j) (by positivity))).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have a4 : (r : ℝ) ^ (b + 3) ≤ 4 ^ (b + 3) * (h : ℝ) ^ (2 * b + 3 + 3) := by
    have := pow_le_pow_left₀ (by linarith) h2 (b + 3)
    rwa [mul_pow, ← pow_mul, show 2 * (b + 3) = 2 * b + 3 + 3 by ring] at this
  have a5 : 1331 * 4 ^ (b + 3) * ε ≤ 1 := by
    refine le_trans ?_ hε
    refine mul_le_mul_of_nonneg_right ?_ hε0
    have b1 : (4 : ℝ) ^ (b + 3) ≤ 1210 ^ (2 * b + 3) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have : (0 : ℝ) < 4 ^ (b + 3) := by positivity
    linarith
  calc 1331 * (r : ℝ) ^ 3 * ε * (r : ℝ) ^ b = 1331 * ε * (r : ℝ) ^ (b + 3) := by rw [pow_add]; ring
    _ ≤ 1331 * ε * (4 ^ (b + 3) * (h : ℝ) ^ (2 * b + 3 + 3)) := mul_le_mul_of_nonneg_left a4 (by positivity)
    _ = (1331 * 4 ^ (b + 3) * ε) * (h : ℝ) ^ (2 * b + 3 + 3) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) a5

lemma ep_le_one (P : Replay.FiniteProductSpace Co Val) (E : Finset ((i : Co) → Val i)) : P.eventProb E ≤ 1 :=
  (ep_mono P (subset_univ E)).trans (le_of_eq P.sum_prob_eq_one)

theorem DP_prob_raw (P : Replay.FiniteProductSpace Co Val) {ρ : J → ℕ} {p : J → ℝ} (hp0 : ∀ j, 0 ≤ p j) {N A : Finset J}
    (hNA : N ⊆ A) (hρ : ∀ j ∈ A, 1 ≤ ρ j) (hM : ∀ j ∈ A, ∀ v, dependsOnlyOn (coB G cs v (ρ j)) (M j v))
    (hp : ∀ j ∈ A, ∀ v, P.eventProb (M j v) ≤ p j) {β : ℕ} (hβ : 10 ≤ β) {ε : ℝ} (hε : 18522 * 1210 ^ β * ε ≤ 1)
    (hmom : ∑ j ∈ A, p j * (ρ j : ℝ) ^ (β + 3) ≤ ε) {c₁ η C₁ : ℝ} (hc : 0 ≤ c₁) (hη : 0 ≤ η)
    (hexp : ∑ j ∈ N, p j * Real.exp (c₁ * (ρ j : ℝ) ^ η) ≤ C₁) (r : ℕ) (hr1 : 14641 ≤ r) (x : S) :
    P.eventProb (DP G M ρ A N x r) ≤ 1331 * (r : ℝ) ^ 3 * (C₁ * Real.exp (-(c₁ * (Nat.sqrt r : ℝ) ^ η))) +
      Real.exp (-2 ^ Nat.log 10 (r / Nat.sqrt r)) := by
  set h := Nat.sqrt r with hh
  have h1 : 121 ≤ h := Nat.le_sqrt.2 (by omega)
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have a1 := near_prob (G := G) P hp0 (N.filter fun j => h < ρ j) (fun j hj => hp j (hNA (mem_filter.1 hj).1)) x (r + 4)
  have a2 : ∑ j ∈ N.filter (fun j => h < ρ j), p j ≤ C₁ * Real.exp (-(c₁ * (h : ℝ) ^ η)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), sum_mul]
    refine le_trans ?_ hexp
    refine (sum_le_sum fun j hj => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
      mul_nonneg (hp0 j) (Real.exp_pos _).le)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc)) (hp0 j)
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (mem_filter.1 hj).2.le) hη
  have a3 : ((2 * (r + 4) + 1 : ℕ) : ℝ) ^ 3 ≤ 1331 * (r : ℝ) ^ 3 := by
    have : ((2 * (r + 4) + 1 : ℕ) : ℝ) ≤ 11 * r := by push_cast; linarith
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) this 3).trans (le_of_eq (by ring))
  have b1 : P.eventProb (RE G M (A.filter fun j => ρ j ≤ h) x r) ≤ Real.exp (-2 ^ Nat.log 10 (r / h)) := by
    have hk : 10 ^ Nat.log 10 (r / h) * h ≤ r :=
      (Nat.mul_le_mul_right h (Nat.pow_log_le_self 10 (Nat.div_pos (Nat.sqrt_le_self r) (by omega)).ne')).trans (Nat.div_mul_le_self r h)
    refine (ep_mono P (re_mono (Subset.refl _) x hk)).trans ?_
    refine reach_exp P h1 hβ (fun j hj => (mem_filter.1 hj).2) (fun j hj => hM j (mem_filter.1 hj).1) (fun y => ?_) _ x
    exact (ep_mono P (re_mono (filter_subset _ A) y le_rfl)).trans (perc_poly P hp0 hρ hM hp hβ hε hmom h (by omega) y)
  refine (ep_union_le P _ _).trans (add_le_add ?_ b1)
  exact a1.trans (mul_le_mul a3 a2 (sum_nonneg fun j _ => hp0 j) (by positivity))

end

/-- The numerical bound behind `DP`. -/
lemma dp_num {c₁ η C₁ : ℝ} (hc : 0 < c₁) (hη : 0 < η) (hC : 0 ≤ C₁) :
    ∃ C c η' : ℝ, 0 < C ∧ 0 < c ∧ 0 < η' ∧ (∀ r : ℕ, 1 ≤ r → r < 14641 → 1 ≤ C * Real.exp (-(c * (r : ℝ) ^ η'))) ∧
      ∀ r : ℕ, 14641 ≤ r → 1331 * (r : ℝ) ^ 3 * (C₁ * Real.exp (-(c₁ * (Nat.sqrt r : ℝ) ^ η))) +
        Real.exp (-2 ^ Nat.log 10 (r / Nat.sqrt r)) ≤ C * Real.exp (-(c * (r : ℝ) ^ η')) := by
  set η' : ℝ := min (η / 2) (1 / 8) with hη'
  have hη'0 : 0 < η' := lt_min (by positivity) (by norm_num)
  set a : ℝ := c₁ * (1 / 2) ^ η with ha
  have ha0 : 0 < a := by positivity
  set c : ℝ := min (a / 2) (1 / 4) with hcdef
  have hc0 : 0 < c := lt_min (by positivity) (by norm_num)
  set K : ℕ := Nat.ceil (3 / η') with hK
  set C₂ : ℝ := (K.factorial : ℝ) / (a / 2) ^ K with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  refine ⟨1331 * C₁ * C₂ + 1 + Real.exp (c * 14641), c, η', by positivity, hc0, hη'0, fun r hr hr2 => ?_, fun r hr => ?_⟩
  · have h1 : (r : ℝ) ^ η' ≤ 14641 := by
      have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
      calc (r : ℝ) ^ η' ≤ (r : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr' ((min_le_right _ _).trans (by norm_num))
        _ ≤ _ := by rw [Real.rpow_one]; exact_mod_cast hr2.le
    have h2 : 1 ≤ Real.exp (c * 14641) * Real.exp (-(c * (r : ℝ) ^ η')) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have : 0 ≤ 1331 * C₁ * C₂ := by positivity
    linarith
  · obtain ⟨h1, h2⟩ := sqrt_facts (show 1 ≤ r by omega)
    set h := Nat.sqrt r with hh
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    have hr0 : (0 : ℝ) < r := by linarith
    have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast h1
    set y : ℝ := (r : ℝ) ^ η' with hy
    have hy0 : 0 < y := by positivity
    have hh2 : 1 / 2 * (r : ℝ) ^ (1 / 2 : ℝ) ≤ h := by
      have : (r : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * h := by
        rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
      linarith
    have k1 : a * y ≤ c₁ * (h : ℝ) ^ η := by
      rw [ha, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hh2 hη.le)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hr0.le]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr' ?_) (by positivity)
      exact (min_le_left _ _).trans (by linarith)
    have k2 : (r : ℝ) ^ 3 ≤ C₂ * Real.exp (a / 2 * y) := by
      have e1 : (r : ℝ) ^ 3 ≤ y ^ K := by
        rw [hy, ← Real.rpow_natCast ((r : ℝ) ^ η') K, ← Real.rpow_mul hr0.le, ← Real.rpow_natCast (r : ℝ) 3]
        refine Real.rpow_le_rpow_of_exponent_le hr' ?_
        have := (div_le_iff₀ hη'0).1 (Nat.le_ceil (3 / η'))
        rw [mul_comm]; exact_mod_cast this
      have e2 := Real.pow_div_factorial_le_exp (a / 2 * y) (by positivity) K
      rw [mul_pow] at e2
      have hfac : (0 : ℝ) < K.factorial := by exact_mod_cast K.factorial_pos
      rw [div_le_iff₀ hfac] at e2
      rw [hC₂, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left e1 (show 0 ≤ (a / 2) ^ K by positivity)]
    have t1 : 1331 * (r : ℝ) ^ 3 * (C₁ * Real.exp (-(c₁ * (h : ℝ) ^ η))) ≤ 1331 * C₁ * C₂ * Real.exp (-(c * y)) := by
      have e1 : Real.exp (-(c₁ * (h : ℝ) ^ η)) ≤ Real.exp (-(a * y)) := Real.exp_le_exp.2 (by linarith)
      calc _ ≤ 1331 * (C₂ * Real.exp (a / 2 * y)) * (C₁ * Real.exp (-(a * y))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left k2 (by norm_num)) (mul_le_mul_of_nonneg_left e1 hC) (by positivity) (by positivity)
        _ = 1331 * C₁ * C₂ * Real.exp (-(a / 2 * y)) := by
            rw [show -(a / 2 * y) = a / 2 * y + -(a * y) by ring, Real.exp_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [min_le_left (a / 2) (1 / 4 : ℝ)])) (by positivity)
    have t2 : Real.exp (-2 ^ Nat.log 10 (r / h)) ≤ 1 * Real.exp (-(c * y)) := by
      rw [one_mul]
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      set k := Nat.log 10 (r / h) with hk
      have q1 : h ≤ r / h := (Nat.le_div_iff_mul_le (by omega)).2 (Nat.sqrt_le r)
      have q2 : r / h < 10 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have q3 : (h : ℝ) ≤ 10 ^ (k + 1) := by exact_mod_cast (q1.trans_lt q2).le
      have q4 : (10 : ℝ) ^ (k + 1) ≤ (2 ^ (k + 1)) ^ 4 := by
        rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have q5 : (r : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ 2 ^ (k + 1) := by
        refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
        refine le_trans ?_ ((hh2.trans q3).trans q4)
        rw [div_pow, ← Real.rpow_natCast ((r : ℝ) ^ (1 / 8 : ℝ)) 4, ← Real.rpow_mul hr0.le]
        rw [show (1 / 8 : ℝ) * ((4 : ℕ) : ℝ) = 1 / 2 by norm_num]
        have : (0 : ℝ) < (r : ℝ) ^ (1 / 2 : ℝ) := by positivity
        linarith
      have q6 : y ≤ (r : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr' (min_le_right _ _)
      have q7 : c * y ≤ 1 / 4 * y := mul_le_mul_of_nonneg_right (min_le_right _ _) hy0.le
      rw [pow_succ] at q5
      linarith
    have t3 : 0 ≤ Real.exp (c * 14641) * Real.exp (-(c * y)) := by positivity
    calc _ ≤ 1331 * C₁ * C₂ * Real.exp (-(c * y)) + 1 * Real.exp (-(c * y)) := add_le_add t1 t2
      _ ≤ _ := by rw [add_mul, add_mul]; linarith

end

end Anderson3D.Msd
