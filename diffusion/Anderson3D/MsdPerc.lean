import Anderson3D.ResetAndGeometry
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Connected sets of local marks

`M j v` is a family of events ("mark of type `j` at the site `v`") on a finite product space; `M j v` reads only
coordinates within distance `ρ j` of `v`, and has probability at most `p j`. For a set `A` of types, a site is *marked*
if some mark of a type in `A` occurs there. `Reach A x r` is the event that a chain of marked sites with steps at most
`4` starts at `x` and reaches distance `r`.

* `reach_step`: `P(Reach x (10 r)) ≤ (12 r + 9)³ Q² + (20 r + 9)³ e`, if `Q` bounds `P(Reach y r)` for all `y` and `e` is the
  sum of `p j` over the types with `ρ j > r`.
* `reach_poly`: every power of `r`, if the total mark probability is small enough and `e` decays fast enough.
* `reach_exp`: if all radii are at most `h`, then `P(Reach x r) ≤ exp (-2 ^ k)` for `r ≥ 10 ^ k h`, without any error term.
* `re_split`: the event `Reach x r` is contained in the union of an event of the marks of a chosen kind with radius
  `> h`, and an event of the remaining marks.

No probability space of the construction, no clock and no parameter of the model occurs here.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open Finset AndersonTools ResetGeom
open scoped BigOperators Classical

noncomputable section

/-- A distance with values in the natural numbers and cubic growth. -/
structure Geo (S : Type*) [Fintype S] where
  d : S → S → ℕ
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  ball : ∀ x r, (univ.filter fun y => d x y ≤ r).card ≤ (2 * r + 1) ^ 3

/-! ### Chains -/

section Chain

variable {S : Type*} [Fintype S] (G : Geo S)

/-- A chain in `T` with steps at most `4` from `x` to distance `r`. -/
def Reaches (T : S → Prop) (x : S) (r : ℕ) : Prop :=
  ∃ (n : ℕ) (γ : ℕ → S), γ 0 = x ∧ (∀ k ≤ n, T (γ k)) ∧ (∀ k < n, G.d (γ k) (γ (k + 1)) ≤ 4) ∧ r ≤ G.d x (γ n)

variable {G}

/-- The chain may be stopped at its first exit. -/
lemma Reaches.local {T : S → Prop} {x : S} {r : ℕ} (h : Reaches G T x r) :
    ∃ (n : ℕ) (γ : ℕ → S), γ 0 = x ∧ (∀ k ≤ n, T (γ k)) ∧ (∀ k < n, G.d (γ k) (γ (k + 1)) ≤ 4) ∧ r ≤ G.d x (γ n) ∧
      ∀ k ≤ n, G.d x (γ k) ≤ r + 4 := by
  obtain ⟨n, γ, h0, hT, hs, hr⟩ := h
  have hex : ∃ k, r ≤ G.d x (γ k) := ⟨n, hr⟩
  set m := Nat.find hex with hm
  have hmn : m ≤ n := Nat.find_min' hex hr
  have hlt : ∀ k < m, G.d x (γ k) < r := fun k hk => not_le.1 (Nat.find_min hex hk)
  refine ⟨m, γ, h0, fun k hk => hT k (hk.trans hmn), fun k hk => hs k (by omega), Nat.find_spec hex, fun k hk => ?_⟩
  rcases hk.eq_or_lt with e | e
  · rcases Nat.eq_zero_or_pos m with e0 | e0
    · rw [e, e0, h0, G.self]; omega
    · have h1 := hlt (m - 1) (by omega)
      have h2 := hs (m - 1) (by omega)
      have h3 := G.tri x (γ (m - 1)) (γ (m - 1 + 1))
      rw [Nat.sub_add_cancel e0] at h2 h3
      rw [e]; omega
  · exact (hlt k e).le.trans (by omega)

lemma Reaches.congr {T T' : S → Prop} {x : S} {r : ℕ} (h : ∀ v, G.d x v ≤ r + 4 → (T v → T' v)) (hR : Reaches G T x r) :
    Reaches G T' x r := by
  obtain ⟨n, γ, h0, hT, hs, hr, hl⟩ := hR.local
  exact ⟨n, γ, h0, fun k hk => h _ (hl k hk) (hT k hk), hs, hr⟩

lemma Reaches.mono_r {T : S → Prop} {x : S} {r r' : ℕ} (h : r' ≤ r) (hR : Reaches G T x r) : Reaches G T x r' := by
  obtain ⟨n, γ, h0, hT, hs, hr⟩ := hR
  exact ⟨n, γ, h0, hT, hs, h.trans hr⟩

lemma Reaches.start {T : S → Prop} {x : S} {r : ℕ} (hR : Reaches G T x r) : T x := by
  obtain ⟨n, γ, h0, hT, _⟩ := hR
  rw [← h0]; exact hT 0 (Nat.zero_le _)

/-- A long chain contains two separated shorter ones. -/
lemma Reaches.split {T : S → Prop} {x : S} {r : ℕ} (hr5 : 5 ≤ r) (hR : Reaches G T x (10 * r)) :
    ∃ y, 6 * r ≤ G.d x y ∧ G.d x y ≤ 6 * r + 4 ∧ Reaches G T x r ∧ Reaches G T y r := by
  have hR0 := hR.mono_r (r' := r) (by omega)
  obtain ⟨n, γ, h0, hT, hs, hr⟩ := hR
  have hex : ∃ k, 6 * r ≤ G.d x (γ k) := ⟨n, by omega⟩
  set m := Nat.find hex with hm
  have hmn : m ≤ n := Nat.find_min' hex (by omega)
  have hge : 6 * r ≤ G.d x (γ m) := Nat.find_spec hex
  have e0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with e | e
    · rw [e, h0, G.self] at hge; omega
    · exact e
  have h1 : G.d x (γ (m - 1)) < 6 * r := not_le.1 (Nat.find_min hex (by omega))
  have h2 := hs (m - 1) (by omega)
  have h3 := G.tri x (γ (m - 1)) (γ (m - 1 + 1))
  rw [Nat.sub_add_cancel e0] at h2 h3
  refine ⟨γ m, hge, by omega, hR0, n - m, fun k => γ (m + k), rfl, fun k hk => hT _ (by omega), fun k hk => ?_, ?_⟩
  · have := hs (m + k) (by omega); rwa [show m + k + 1 = m + (k + 1) by omega] at this
  · have h4 := G.tri x (γ m) (γ n)
    simp only [Nat.add_sub_cancel' hmn]; omega

end Chain

/-! ### Probabilities -/

section Prob

variable {Co : Type*} [Fintype Co] [DecidableEq Co] {Val : Co → Type*} [∀ i, Fintype (Val i)] [∀ i, DecidableEq (Val i)]

lemma sum_biUnion_le' {β : Type*} [DecidableEq β] {f : β → ℝ} (hf : ∀ ω, 0 ≤ f ω) {α : Type*} (s : Finset α)
    (E : α → Finset β) : ∑ ω ∈ s.biUnion E, f ω ≤ ∑ a ∈ s, ∑ ω ∈ E a, f ω := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have := sum_union_inter (s₁ := E a) (s₂ := s.biUnion E) (f := f)
    have h2 : 0 ≤ ∑ ω ∈ E a ∩ s.biUnion E, f ω := sum_nonneg fun ω _ => hf ω
    linarith

lemma ep_biUnion_le (P : Replay.FiniteProductSpace Co Val) {α : Type*} (s : Finset α) (E : α → Finset ((i : Co) → Val i)) :
    P.eventProb (s.biUnion E) ≤ ∑ a ∈ s, P.eventProb (E a) := by
  unfold Replay.FiniteProductSpace.eventProb
  convert sum_biUnion_le' P.prob_nonneg s E

lemma ep_union_le (P : Replay.FiniteProductSpace Co Val) (E F : Finset ((i : Co) → Val i)) :
    P.eventProb (E ∪ F) ≤ P.eventProb E + P.eventProb F := by
  unfold Replay.FiniteProductSpace.eventProb
  have := sum_union_inter (s₁ := E) (s₂ := F) (f := P.prob)
  have h2 : 0 ≤ ∑ ω ∈ E ∩ F, P.prob ω := sum_nonneg fun ω _ => P.prob_nonneg ω
  linarith

lemma ep_mono (P : Replay.FiniteProductSpace Co Val) {E F : Finset ((i : Co) → Val i)} (h : E ⊆ F) :
    P.eventProb E ≤ P.eventProb F := sum_le_sum_of_subset_of_nonneg h fun ω _ _ => P.prob_nonneg ω

lemma ep_nonneg (P : Replay.FiniteProductSpace Co Val) (E : Finset ((i : Co) → Val i)) : 0 ≤ P.eventProb E :=
  sum_nonneg fun ω _ => P.prob_nonneg ω

variable {S : Type*} [Fintype S] [DecidableEq S] (G : Geo S) (cs : Co → S)

/-- Coordinates at sites within distance `r` of `x`. -/
def coB (x : S) (r : ℕ) : Finset Co := univ.filter fun c => G.d x (cs c) ≤ r

variable {J : Type*} (M : J → S → Finset ((i : Co) → Val i))

/-- The site `v` carries a mark of a type in `A`. -/
def Mk (A : Finset J) (ω : (i : Co) → Val i) (v : S) : Prop := ∃ j ∈ A, ω ∈ M j v

/-- The event of a chain of marked sites from `x` to distance `r`. -/
def RE (A : Finset J) (x : S) (r : ℕ) : Finset ((i : Co) → Val i) := univ.filter fun ω => Reaches G (Mk M A ω) x r

/-- A mark of a type in `A` within distance `r` of `x`. -/
def Near (A : Finset J) (x : S) (r : ℕ) : Finset ((i : Co) → Val i) :=
  (univ.filter fun v => G.d x v ≤ r).biUnion fun v => A.biUnion fun j => M j v

variable {G cs M}

lemma near_prob (P : Replay.FiniteProductSpace Co Val) {p : J → ℝ} (hp0 : ∀ j, 0 ≤ p j) (A : Finset J)
    (hp : ∀ j ∈ A, ∀ v, P.eventProb (M j v) ≤ p j) (x : S) (r : ℕ) :
    P.eventProb (Near G M A x r) ≤ ((2 * r + 1 : ℕ) : ℝ) ^ 3 * ∑ j ∈ A, p j := by
  have h0 : 0 ≤ ∑ j ∈ A, p j := sum_nonneg fun j _ => hp0 j
  calc _ ≤ ∑ _v ∈ univ.filter fun v => G.d x v ≤ r, ∑ j ∈ A, p j :=
        (ep_biUnion_le P _ _).trans (sum_le_sum fun v _ => (ep_biUnion_le P _ _).trans (sum_le_sum fun j hj => hp j hj v))
    _ = ((univ.filter fun v => G.d x v ≤ r).card : ℝ) * ∑ j ∈ A, p j := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast G.ball x r) h0

/-- The event reads only coordinates near `x`, if all radii are small. -/
lemma re_supp {ρ : J → ℕ} {A : Finset J} {r : ℕ} (hρ : ∀ j ∈ A, ρ j ≤ r)
    (hM : ∀ j ∈ A, ∀ v, dependsOnlyOn (coB G cs v (ρ j)) (M j v)) (x : S) :
    dependsOnlyOn (coB G cs x (2 * r + 4)) (RE G M A x r) := by
  have key : ∀ ω₁ ω₂ : (i : Co) → Val i, (∀ i ∈ coB G cs x (2 * r + 4), ω₁ i = ω₂ i) → ω₁ ∈ RE G M A x r → ω₂ ∈ RE G M A x r := by
    intro ω₁ ω₂ h h1
    simp only [RE, mem_filter, mem_univ, true_and] at h1 ⊢
    refine h1.congr fun v hv => ?_
    rintro ⟨j, hj, hm⟩
    refine ⟨j, hj, (hM j hj v ω₁ ω₂ fun i hi => h i ?_).1 hm⟩
    simp only [coB, mem_filter, mem_univ, true_and] at hi ⊢
    have := G.tri x v (cs i); have := hρ j hj; omega
  exact fun ω₁ ω₂ h => ⟨key ω₁ ω₂ h, key ω₂ ω₁ fun i hi => (h i hi).symm⟩

/-- **One step of the scale induction without large marks.** -/
theorem reach_small (P : Replay.FiniteProductSpace Co Val) {ρ : J → ℕ} {A : Finset J} {r : ℕ} (hr : 5 ≤ r)
    (hρ : ∀ j ∈ A, ρ j ≤ r) (hM : ∀ j ∈ A, ∀ v, dependsOnlyOn (coB G cs v (ρ j)) (M j v)) {Q : ℝ}
    (hQ : ∀ y, P.eventProb (RE G M A y r) ≤ Q) (x : S) :
    P.eventProb (RE G M A x (10 * r)) ≤ ((12 * r + 9 : ℕ) : ℝ) ^ 3 * Q ^ 2 := by
  have hQ0 : 0 ≤ Q := (ep_nonneg P _).trans (hQ x)
  have hsub : RE G M A x (10 * r) ⊆ (univ.filter fun y => 6 * r ≤ G.d x y ∧ G.d x y ≤ 6 * r + 4).biUnion fun y =>
      RE G M A x r ∩ RE G M A y r := by
    intro ω hω
    simp only [RE, mem_filter, mem_univ, true_and] at hω
    obtain ⟨y, h1, h2, h3, h4⟩ := hω.split hr
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_inter, RE]
    exact ⟨y, ⟨h1, h2⟩, h3, h4⟩
  have hdis : ∀ y, 6 * r ≤ G.d x y → Disjoint (coB G cs x (2 * r + 4)) (coB G cs y (2 * r + 4)) := by
    intro y hy
    refine disjoint_left.2 fun c hc hc' => ?_
    simp only [coB, mem_filter, mem_univ, true_and] at hc hc'
    have := G.tri x (cs c) y; rw [G.symm (cs c) y] at this; omega
  calc _ ≤ ∑ y ∈ univ.filter fun y => 6 * r ≤ G.d x y ∧ G.d x y ≤ 6 * r + 4, P.eventProb (RE G M A x r ∩ RE G M A y r) :=
        (ep_mono P hsub).trans (ep_biUnion_le P _ _)
    _ ≤ ∑ _y ∈ univ.filter fun y => 6 * r ≤ G.d x y ∧ G.d x y ≤ 6 * r + 4, Q ^ 2 := by
        refine sum_le_sum fun y hy => ?_
        rw [eventProb_inter_disjoint_supp P (hdis y (mem_filter.1 hy).2.1) _ _ (re_supp hρ hM x) (re_supp hρ hM y), sq]
        exact mul_le_mul (hQ x) (hQ y) (ep_nonneg P _) hQ0
    _ = ((univ.filter fun y => 6 * r ≤ G.d x y ∧ G.d x y ≤ 6 * r + 4).card : ℝ) * Q ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg Q)
        have h1 : (univ.filter fun y => 6 * r ≤ G.d x y ∧ G.d x y ≤ 6 * r + 4).card ≤ (2 * (6 * r + 4) + 1) ^ 3 :=
          (card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2.2⟩).trans (G.ball x (6 * r + 4))
        have h2 : (2 * (6 * r + 4) + 1) = 12 * r + 9 := by ring
        rw [h2] at h1
        exact_mod_cast h1

/-- **A long chain needs a large mark or a chain of small marks.** -/
lemma re_split (A B : Finset J) (x : S) (r : ℕ) :
    RE G M A x r ⊆ RE G M B x r ∪ Near G M (A \ B) x (r + 4) := by
  intro ω hω
  simp only [RE, mem_filter, mem_univ, true_and, mem_union] at hω ⊢
  by_cases h : ω ∈ Near G M (A \ B) x (r + 4)
  · exact Or.inr h
  · refine Or.inl (hω.congr fun v hv => ?_)
    rintro ⟨j, hj, hm⟩
    by_cases hB : j ∈ B
    · exact ⟨j, hB, hm⟩
    · refine absurd ?_ h
      simp only [Near, mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨v, hv, j, mem_sdiff.2 ⟨hj, hB⟩, hm⟩

lemma re_mono {A B : Finset J} (hAB : B ⊆ A) (x : S) {r r' : ℕ} (hr : r' ≤ r) : RE G M B x r ⊆ RE G M A x r' := by
  intro ω hω
  simp only [RE, mem_filter, mem_univ, true_and] at hω ⊢
  exact (hω.congr fun v _ ⟨j, hj, hm⟩ => ⟨j, hAB hj, hm⟩).mono_r hr

/-- **One step of the scale induction.** -/
theorem reach_step (P : Replay.FiniteProductSpace Co Val) {ρ : J → ℕ} {p : J → ℝ} (hp0 : ∀ j, 0 ≤ p j) {A : Finset J}
    (hM : ∀ j ∈ A, ∀ v, dependsOnlyOn (coB G cs v (ρ j)) (M j v)) (hp : ∀ j ∈ A, ∀ v, P.eventProb (M j v) ≤ p j)
    {r : ℕ} (hr : 5 ≤ r) {Q : ℝ} (hQ : ∀ y, P.eventProb (RE G M A y r) ≤ Q) (x : S) :
    P.eventProb (RE G M A x (10 * r)) ≤
      ((12 * r + 9 : ℕ) : ℝ) ^ 3 * Q ^ 2 + ((20 * r + 9 : ℕ) : ℝ) ^ 3 * ∑ j ∈ A.filter (fun j => r < ρ j), p j := by
  set B := A.filter fun j => ρ j ≤ r with hB
  have hBA : B ⊆ A := filter_subset _ _
  have hAB : A \ B = A.filter fun j => r < ρ j := by
    ext j; simp only [hB, mem_sdiff, mem_filter, not_and, not_le]; tauto
  have h1 := reach_small P hr (fun j hj => (mem_filter.1 hj).2) (fun j hj => hM j (hBA hj))
    (fun y => (ep_mono P (re_mono hBA y le_rfl)).trans (hQ y)) x
  have h2 := near_prob (G := G) P hp0 (A \ B) (fun j hj => hp j (mem_sdiff.1 hj).1) x (10 * r + 4)
  rw [hAB] at h2
  refine (ep_mono P (re_split A B x (10 * r))).trans ((ep_union_le P _ _).trans (add_le_add h1 ?_))
  rw [hAB]
  rwa [show 2 * (10 * r + 4) + 1 = 20 * r + 9 by ring] at h2

/-- **Every power.** -/
theorem reach_poly (P : Replay.FiniteProductSpace Co Val) {ρ : J → ℕ} {p : J → ℝ} (hp0 : ∀ j, 0 ≤ p j) {A : Finset J}
    (hM : ∀ j ∈ A, ∀ v, dependsOnlyOn (coB G cs v (ρ j)) (M j v)) (hp : ∀ j ∈ A, ∀ v, P.eventProb (M j v) ≤ p j)
    {β : ℕ} (hβ : 10 ≤ β) {ε : ℝ} (hε : 18522 * 1210 ^ β * ε ≤ 1) (htot : ∑ j ∈ A, p j ≤ ε)
    (hlarge : ∀ r : ℕ, 1 ≤ r → ∑ j ∈ A.filter (fun j => r < ρ j), p j ≤ ε / (r : ℝ) ^ (β + 3)) (r : ℕ) (hr1 : 1 ≤ r) (x : S) :
    P.eventProb (RE G M A x r) ≤ 1 / (r : ℝ) ^ β := by
  have hε0 : 0 ≤ ε := (sum_nonneg fun j _ => hp0 j).trans htot
  induction r using Nat.strong_induction_on generalizing x with
  | _ r ih =>
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
    rcases Nat.lt_or_ge r 1210 with hlt | hge
    · -- start: the site itself is marked
      have h1 : P.eventProb (RE G M A x r) ≤ ε := by
        have hsub : RE G M A x r ⊆ A.biUnion fun j => M j x := by
          intro ω hω
          simp only [RE, mem_filter, mem_univ, true_and] at hω
          obtain ⟨j, hj, hm⟩ := hω.start
          exact mem_biUnion.2 ⟨j, hj, hm⟩
        exact (ep_mono P hsub).trans ((ep_biUnion_le P _ _).trans ((sum_le_sum fun j hj => hp j hj x).trans htot))
      rw [le_div_iff₀ (by positivity)]
      have h2 : (r : ℝ) ^ β ≤ 1210 ^ β := pow_le_pow_left₀ hr0.le (by exact_mod_cast hlt.le) β
      have h3 : P.eventProb (RE G M A x r) * (r : ℝ) ^ β ≤ ε * 1210 ^ β := mul_le_mul h1 h2 (by positivity) hε0
      have h4 : 0 ≤ ε * (1210 : ℝ) ^ β := by positivity
      nlinarith
    · set s := r / 10 with hs
      have hs1 : 121 ≤ s := by omega
      have hs2 : 10 * s ≤ r := by omega
      have hs3 : r ≤ 11 * s := by omega
      have hsR : (121 : ℝ) ≤ s := by exact_mod_cast hs1
      have hs0 : (0 : ℝ) < s := by linarith
      have h1 := reach_step P hp0 hM hp (r := s) (by omega) (fun y => ih s (by omega) (by omega) y) x
      refine (ep_mono P (re_mono (Subset.refl A) x hs2)).trans (h1.trans ?_)
      have h2 := hlarge s (by omega)
      have a1 : ((12 * s + 9 : ℕ) : ℝ) ^ 3 ≤ 2197 * (s : ℝ) ^ 3 := by
        have : ((12 * s + 9 : ℕ) : ℝ) ≤ 13 * s := by push_cast; linarith
        refine (pow_le_pow_left₀ (Nat.cast_nonneg _) this 3).trans (le_of_eq (by ring))
      have a2 : ((20 * s + 9 : ℕ) : ℝ) ^ 3 ≤ 9261 * (s : ℝ) ^ 3 := by
        have : ((20 * s + 9 : ℕ) : ℝ) ≤ 21 * s := by push_cast; linarith
        refine (pow_le_pow_left₀ (Nat.cast_nonneg _) this 3).trans (le_of_eq (by ring))
      have hsb : (0 : ℝ) < (s : ℝ) ^ β := by positivity
      -- `4394 s³ 11^β ≤ s^β`
      have a3 : 4394 * (s : ℝ) ^ 3 * 11 ^ β ≤ (s : ℝ) ^ β := by
        have b1 : ((11 : ℝ) ^ β) ^ 2 ≤ (s : ℝ) ^ β := by
          rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) β
        have b2 : (4394 * (s : ℝ) ^ 3) ^ 2 ≤ (s : ℝ) ^ β := by
          have b3 : (s : ℝ) ^ 10 ≤ (s : ℝ) ^ β := pow_le_pow_right₀ (by linarith) hβ
          have b4 : (121 : ℝ) ^ 4 ≤ (s : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hsR 4
          have b5 : (4394 * (s : ℝ) ^ 3) ^ 2 = 19307236 * (s : ℝ) ^ 6 := by ring
          have b6 : (s : ℝ) ^ 10 = (s : ℝ) ^ 4 * (s : ℝ) ^ 6 := by ring
          rw [b5]; refine le_trans ?_ b3
          rw [b6]; exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) b4) (by positivity)
        refine (abs_le_of_sq_le_sq' ?_ hsb.le).2
        rw [mul_pow, sq ((s : ℝ) ^ β)]
        exact mul_le_mul b2 b1 (by positivity) hsb.le
      have a4 : 18522 * ε * 11 ^ β ≤ 1 := by
        refine le_trans ?_ hε
        have : (11 : ℝ) ^ β ≤ 1210 ^ β := pow_le_pow_left₀ (by norm_num) (by norm_num) β
        nlinarith
      have c1 : ((12 * s + 9 : ℕ) : ℝ) ^ 3 * (1 / (s : ℝ) ^ β) ^ 2 ≤ 1 / 2 * (1 / (11 ^ β * (s : ℝ) ^ β)) := by
        refine (mul_le_mul_of_nonneg_right a1 (sq_nonneg _)).trans ?_
        rw [div_pow, one_pow, mul_one_div, ← one_div_mul_one_div, ← mul_assoc, mul_one_div, div_le_div_iff₀ (by positivity) hsb]
        have : (0 : ℝ) < 11 ^ β := by positivity
        rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ this]
        nlinarith [mul_le_mul_of_nonneg_right a3 hsb.le]
      have c2 : ((20 * s + 9 : ℕ) : ℝ) ^ 3 * ∑ j ∈ A.filter (fun j => s < ρ j), p j ≤ 1 / 2 * (1 / (11 ^ β * (s : ℝ) ^ β)) := by
        refine (mul_le_mul a2 h2 (sum_nonneg fun j _ => hp0 j) (by positivity)).trans ?_
        have e : 9261 * (s : ℝ) ^ 3 * (ε / (s : ℝ) ^ (β + 3)) = 9261 * ε / (s : ℝ) ^ β := by
          rw [pow_add]; field_simp
        have : (0 : ℝ) < 11 ^ β := by positivity
        rw [e, div_le_iff₀ hsb]
        have e2 : 1 / 2 * (1 / (11 ^ β * (s : ℝ) ^ β)) * (s : ℝ) ^ β = 1 / 2 / 11 ^ β := by field_simp
        rw [e2, le_div_iff₀ this]; linarith
      have c3 : 1 / (11 ^ β * (s : ℝ) ^ β) ≤ 1 / (r : ℝ) ^ β := by
        rw [← mul_pow]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hr0.le (by exact_mod_cast hs3) β)
      linarith

/-- **Chains of small marks are exponentially rare.** -/
theorem reach_exp (P : Replay.FiniteProductSpace Co Val) {ρ : J → ℕ} {A : Finset J} {h β : ℕ} (hh : 121 ≤ h) (hβ : 10 ≤ β)
    (hρ : ∀ j ∈ A, ρ j ≤ h) (hM : ∀ j ∈ A, ∀ v, dependsOnlyOn (coB G cs v (ρ j)) (M j v))
    (hs : ∀ y, P.eventProb (RE G M A y h) ≤ 1 / (h : ℝ) ^ β) (k : ℕ) (x : S) :
    P.eventProb (RE G M A x (10 ^ k * h)) ≤ Real.exp (-2 ^ k) := by
  have hhR : (121 : ℝ) ≤ h := by exact_mod_cast hh
  have key : ∀ k : ℕ, ∀ x, 2197000 * ((10 ^ k * h : ℕ) : ℝ) ^ 3 * P.eventProb (RE G M A x (10 ^ k * h)) ≤ Real.exp (-2 ^ k) := by
    intro k
    induction k with
    | zero =>
      intro x
      rw [pow_zero, one_mul, pow_zero]
      have h1 : P.eventProb (RE G M A x h) ≤ 1 / (h : ℝ) ^ 10 :=
        (hs x).trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) hβ))
      have h2 : (121 : ℝ) ^ 7 ≤ (h : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hhR 7
      have h3 : 2197000 * (h : ℝ) ^ 3 * (1 / (h : ℝ) ^ 10) = 2197000 / (h : ℝ) ^ 7 := by field_simp
      have h4 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_three.le)
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
      rw [h3]
      refine le_trans ?_ h4
      rw [div_le_iff₀ (by positivity)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by norm_num))
      norm_num
    | succ k ih =>
      intro x
      set r := 10 ^ k * h with hr
      have hr1 : h ≤ r := Nat.le_mul_of_pos_left h (by positivity)
      have hrR : (121 : ℝ) ≤ r := by exact_mod_cast hh.trans hr1
      have e : 10 ^ (k + 1) * h = 10 * r := by rw [hr, pow_succ]; ring
      have hc : 0 < 2197000 * (r : ℝ) ^ 3 := by positivity
      set Q := Real.exp (-2 ^ k) / (2197000 * (r : ℝ) ^ 3) with hQ
      have h1 : ∀ y, P.eventProb (RE G M A y r) ≤ Q := fun y => by
        rw [hQ, le_div_iff₀ hc, mul_comm]; exact ih y
      have h2 := reach_small P (by omega) (fun j hj => (hρ j hj).trans hr1) hM h1 x
      have a1 : ((12 * r + 9 : ℕ) : ℝ) ^ 3 ≤ 2197 * (r : ℝ) ^ 3 := by
        have : ((12 * r + 9 : ℕ) : ℝ) ≤ 13 * r := by push_cast; linarith
        refine (pow_le_pow_left₀ (Nat.cast_nonneg _) this 3).trans (le_of_eq (by ring))
      have h3 := h2.trans (mul_le_mul_of_nonneg_right a1 (sq_nonneg Q))
      rw [e]
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
      have e2 : Real.exp (-2 ^ (k + 1)) = Real.exp (-2 ^ k) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [e2, hQ]; push_cast; field_simp; ring
  have h1 := key k x
  have h2 : (1 : ℝ) ≤ ((10 ^ k * h : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ 10 ^ k * h from Nat.mul_pos (by positivity) (by omega))
  have h3 : (1 : ℝ) ≤ 2197000 * ((10 ^ k * h : ℕ) : ℝ) ^ 3 := by nlinarith [one_le_pow₀ h2 (n := 3)]
  exact (le_mul_of_one_le_left (ep_nonneg P _) h3).trans h1

/-! ### Components -/

/-- `y` lies in the component of `x` (steps at most `4`). -/
def Conn (T : S → Prop) (x y : S) : Prop :=
  ∃ (n : ℕ) (γ : ℕ → S), γ 0 = x ∧ γ n = y ∧ (∀ k ≤ n, T (γ k)) ∧ ∀ k < n, G.d (γ k) (γ (k + 1)) ≤ 4

/-- Component of `x`; empty if `x` is not marked. -/
def comp (G : Geo S) (T : S → Prop) (x : S) : Finset S := univ.filter fun y => Conn (G := G) T x y

/-- Radius of the component. -/
def compRad (G : Geo S) (T : S → Prop) (x : S) : ℕ := (comp G T x).sup fun y => G.d x y

lemma reaches_of_rad {T : S → Prop} {x : S} {r : ℕ} (hr : 1 ≤ r) (h : r ≤ compRad G T x) : Reaches G T x r := by
  have hne : (comp G T x).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    rw [compRad, h0, sup_empty] at h
    simp at h; omega
  obtain ⟨y, hy, e⟩ := exists_mem_eq_sup _ hne fun y => G.d x y
  obtain ⟨n, γ, h0, hn, hT, hs⟩ := (mem_filter.1 hy).2
  exact ⟨n, γ, h0, hT, hs, by rw [hn, ← e]; exact h⟩

lemma comp_card (T : S → Prop) (x : S) : (comp G T x).card ≤ (2 * compRad G T x + 1) ^ 3 :=
  (card_le_card fun _ hy => mem_filter.2 ⟨mem_univ _, le_sup (f := fun y => G.d x y) hy⟩).trans (G.ball x _)

/-- Expectation on the finite product space. -/
def Ex (P : Replay.FiniteProductSpace Co Val) (f : ((i : Co) → Val i) → ℝ) : ℝ := ∑ ω, P.prob ω * f ω

/-- **Moments of the size of a component.** -/
theorem comp_moment (P : Replay.FiniteProductSpace Co Val) {A : Finset J} {β q : ℕ} (hq : 3 * q + 2 ≤ β) (x : S)
    (hs : ∀ r : ℕ, 1 ≤ r → P.eventProb (RE G M A x r) ≤ 1 / (r : ℝ) ^ β) :
    Ex P (fun ω => ((comp G (Mk M A ω) x).card : ℝ) ^ q) ≤ 1 + 2 * 27 ^ q := by
  obtain ⟨R, hR⟩ : ∃ R, ∀ y, G.d x y ≤ R := ⟨univ.sup fun y => G.d x y, fun y => le_sup (f := fun y => G.d x y) (mem_univ y)⟩
  have hpt : ∀ ω, ((comp G (Mk M A ω) x).card : ℝ) ^ q ≤
      1 + ∑ r ∈ Icc 1 R, (27 : ℝ) ^ q * (r : ℝ) ^ (3 * q) * (if ω ∈ RE G M A x r then 1 else 0) := by
    intro ω
    set ρ := compRad G (Mk M A ω) x with hρ
    have h0 : ∀ r ∈ Icc 1 R, 0 ≤ (27 : ℝ) ^ q * (r : ℝ) ^ (3 * q) * (if ω ∈ RE G M A x r then 1 else 0) := fun r _ => by
      split_ifs <;> positivity
    have h1 : ((comp G (Mk M A ω) x).card : ℝ) ≤ (2 * ρ + 1) ^ 3 := by exact_mod_cast comp_card (G := G) (Mk M A ω) x
    have h2 : ((comp G (Mk M A ω) x).card : ℝ) ^ q ≤ ((2 * (ρ : ℝ) + 1) ^ 3) ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 q
    refine h2.trans ?_
    rcases Nat.eq_zero_or_pos ρ with e | e
    · rw [e]; simp only [Nat.cast_zero, mul_zero, zero_add, one_pow]
      linarith [sum_nonneg h0]
    · have hmem : ω ∈ RE G M A x ρ := mem_filter.2 ⟨mem_univ _, reaches_of_rad e le_rfl⟩
      have hρR : ρ ≤ R := Finset.sup_le fun y _ => hR y
      have h3 := single_le_sum h0 (mem_Icc.2 ⟨e, hρR⟩)
      rw [ite_eq_left hmem, mul_one] at h3
      have h4 : ((2 * (ρ : ℝ) + 1) ^ 3) ^ q ≤ 27 ^ q * (ρ : ℝ) ^ (3 * q) := by
        have h5 : (1 : ℝ) ≤ ρ := by exact_mod_cast e
        have h6 : (2 * (ρ : ℝ) + 1) ^ 3 ≤ (3 * ρ) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        refine (pow_le_pow_left₀ (by positivity) h6 q).trans (le_of_eq ?_)
        rw [mul_pow, mul_pow, ← pow_mul (ρ : ℝ) 3 q]; norm_num
      linarith
  have hsum : ∑ r ∈ Icc 1 R, 1 / (r : ℝ) ^ 2 ≤ 2 := by
    have : ∀ N : ℕ, ∑ r ∈ Icc 1 N, 1 / (r : ℝ) ^ 2 ≤ 2 - 1 / (max N 1 : ℝ) + (if N = 0 then -1 else 0) := by
      intro N
      induction N with
      | zero => norm_num
      | succ N ih =>
        have e3 : (max ((N + 1 : ℕ) : ℝ) 1) = ((N + 1 : ℕ) : ℝ) := max_eq_left (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N])
        rw [e3, ite_eq_right (Nat.succ_ne_zero N), add_zero, sum_Icc_succ_top (by omega)]
        have h1 : 1 / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (max N 1 : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) + (if N = 0 then 1 else 0) := by
          rcases Nat.eq_zero_or_pos N with e | e
          · subst e; norm_num
          · have h2 : (1 : ℝ) ≤ N := by exact_mod_cast e
            rw [max_eq_left h2, ite_eq_right (by omega), add_zero, div_sub_div _ _ (by positivity) (by positivity),
              div_le_div_iff₀ (by positivity) (by positivity)]
            push_cast; nlinarith
        split_ifs at ih h1 <;> linarith
    refine (this R).trans ?_
    have h1 : (0 : ℝ) ≤ 1 / (max R 1 : ℝ) := by positivity
    split_ifs <;> linarith
  calc Ex P (fun ω => ((comp G (Mk M A ω) x).card : ℝ) ^ q)
      ≤ ∑ ω, P.prob ω * (1 + ∑ r ∈ Icc 1 R, (27 : ℝ) ^ q * (r : ℝ) ^ (3 * q) * (if ω ∈ RE G M A x r then 1 else 0)) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (P.prob_nonneg ω)
    _ = 1 + ∑ r ∈ Icc 1 R, (27 : ℝ) ^ q * (r : ℝ) ^ (3 * q) * P.eventProb (RE G M A x r) := by
        simp only [mul_add, mul_one, sum_add_distrib, P.sum_prob_eq_one, mul_sum]
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [Replay.FiniteProductSpace.eventProb, mul_sum, ← sum_filter_add_sum_filter_not univ (fun ω => ω ∈ RE G M A x r)]
        rw [sum_eq_zero (s := univ.filter fun ω => ¬ω ∈ RE G M A x r) fun ω hω => by
          rw [ite_eq_right (mem_filter.1 hω).2]; ring, add_zero]
        refine sum_congr (by ext; simp) fun ω hω => ?_
        rw [ite_eq_left hω]; ring
    _ ≤ 1 + ∑ r ∈ Icc 1 R, (27 : ℝ) ^ q * (1 / (r : ℝ) ^ 2) := by
        refine add_le_add le_rfl (sum_le_sum fun r hr => ?_)
        have hr1 := (mem_Icc.1 hr).1
        have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (mul_le_mul_of_nonneg_left (hs r hr1) (by positivity)).trans ?_
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
        exact pow_le_pow_right₀ hrR hq
    _ ≤ _ := by rw [← mul_sum]; nlinarith [pow_pos (show (0 : ℝ) < 27 by norm_num) q]

end Prob

end

end Anderson3D.Msd
