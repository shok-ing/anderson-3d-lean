import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic

/-!
# Stability of an adaptive run whose tests carry a common factor

Standalone lemmas (Mathlib only) for the limit law of the first stages of the run.

* `hist`, `hist_eventually`: if every answer along the limit history is eventually the limit answer, then
  every finite history is eventually the limit history.
* `le_iff_eventually`: a comparison with convergent sides has an eventually constant answer unless the two
  limits are equal.
* `exists_factor`: one factor `κ` in a given interval for which no tie `φ = κ c`, `φ = c / κ` occurs
  in a countable family.  A function `φ` which does not depend on the energy, or vanishes, is no exception:
  the only hypothesis is `c ≠ 0`.
* `run_eventually`: the two together, for a countable family of runs.
* `ceil_eventually`, `ceil_eventually_left`, `countable_ties_of_injOn`: rounded sizes.
* `find_eventually`: the least index with a stable property is eventually constant.
* `greedy_cuts`: greedy merging of the cells of a mesh; number of cells compared with any finite set of cuts.
* `grid_step`: first point of a geometric grid at which a score reaches a threshold.

No `sorry`, no custom axioms.
-/

namespace Anderson3D.PrefixLemma

open Filter Topology Set

/-! ## Histories -/

/-- History (latest answer first) of an adaptive run; `ans h` is the answer after the history `h`. -/
def hist {α : Type*} (ans : List α → α) : ℕ → List α
  | 0 => []
  | n + 1 => ans (hist ans n) :: hist ans n

/-- Only the answers along the limit history matter. -/
theorem hist_eventually {α X : Type*} {l : Filter X} (ans : X → List α → α) (ans₀ : List α → α)
    (N : ℕ) (h : ∀ n < N, ∀ᶠ x in l, ans x (hist ans₀ n) = ans₀ (hist ans₀ n)) :
    ∀ᶠ x in l, ∀ n ≤ N, hist (ans x) n = hist ans₀ n := by
  induction N with
  | zero => exact Eventually.of_forall fun x n hn => by rw [Nat.le_zero.1 hn]; rfl
  | succ N ih =>
    filter_upwards [ih fun n hn => h n (hn.trans N.lt_succ_self), h N N.lt_succ_self] with x h1 h2 n hn
    rcases Nat.lt_or_ge n (N + 1) with hlt | hge
    · exact h1 n (Nat.lt_succ_iff.1 hlt)
    · obtain rfl : n = N + 1 := le_antisymm hn hge
      change ans x (hist (ans x) N) :: hist (ans x) N = _
      rw [h1 N le_rfl, h2]; rfl

/-! ## One comparison -/

/-- A comparison with convergent sides is eventually constant, unless there is a tie in the limit. -/
theorem le_iff_eventually {X : Type*} {l : Filter X} {f g : X → ℝ} {f₀ g₀ : ℝ} (hf : Tendsto f l (𝓝 f₀))
    (hg : Tendsto g l (𝓝 g₀)) (hne : f₀ ≠ g₀) : ∀ᶠ x in l, (f x ≤ g x ↔ f₀ ≤ g₀) := by
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [hf.eventually_lt hg h] with x hx
    exact ⟨fun _ => h.le, fun _ => hx.le⟩
  · filter_upwards [hg.eventually_lt hf h] with x hx
    exact ⟨fun h' => absurd h' (not_le.2 hx), fun h' => absurd h' (not_le.2 h)⟩

/-- **The factor.**  In every interval there is one `κ > 0` with no tie in a countable family of tests
`φ ≤ κ c` and `φ ≤ c / κ`, `c ≠ 0`. -/
theorem exists_factor {J : Type*} [Countable J] (φ c : J → ℝ) (hc : ∀ j, c j ≠ 0) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) : ∃ κ ∈ Ioo a b, ∀ j, φ j ≠ κ * c j ∧ φ j ≠ c j / κ := by
  have h1 : (⋃ j, ({φ j / c j, c j / φ j} : Set ℝ)).Countable :=
    countable_iUnion fun j => (Set.toFinite _).countable
  obtain ⟨κ, hκ, hn⟩ : (Ioo a b \ ⋃ j, ({φ j / c j, c j / φ j} : Set ℝ)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    exact (Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 hab)) (h1.mono h)
  have hκ0 : 0 < κ := ha.trans_lt hκ.1
  refine ⟨κ, hκ, fun j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact hn (mem_iUnion.2 ⟨j, Or.inl (by rw [h, mul_div_cancel_right₀ _ (hc j)])⟩)
  · refine hn (mem_iUnion.2 ⟨j, Or.inr ?_⟩)
    rw [mem_singleton_iff, h, div_div_cancel₀ (hc j)]

/-! ## The run -/

/-- One test: tested value, threshold, and whether the factor multiplies or divides the threshold. -/
structure Test where
  val : ℝ
  thr : ℝ
  up : Bool

/-- Threshold with the factor. -/
noncomputable def Test.lim (T : Test) (κ : ℝ) : ℝ := if T.up then T.thr / κ else κ * T.thr

open Classical in
/-- Answer of a test. -/
noncomputable def Test.ans (T : Test) (κ : ℝ) : Bool := decide (T.val ≤ T.lim κ)

/-- **Prefix lemma.**  `T i x h` is the test of run `i` at the parameter `x` after the history `h` and
`T₀ i h` the test in the limit.  **The test does not depend on `κ`; `κ` acts through the history only.**
The thresholds in the limit are not zero.  Then there is one factor `κ` in the given interval, the same for
all runs, tests and lengths, such that every run whose tests converge along its limit history for `κ`
eventually has the limit history, for every length. -/
theorem run_eventually {I X : Type*} [Countable I] {l : Filter X} (T : I → X → List Bool → Test)
    (T₀ : I → List Bool → Test) (h0 : ∀ i h, (T₀ i h).thr ≠ 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ κ ∈ Ioo a b, ∀ i N,
      (∀ n < N, let h := hist (fun h => (T₀ i h).ans κ) n
        Tendsto (fun x => (T i x h).val) l (𝓝 (T₀ i h).val) ∧
        Tendsto (fun x => (T i x h).thr) l (𝓝 (T₀ i h).thr) ∧ ∀ᶠ x in l, (T i x h).up = (T₀ i h).up) →
      ∀ᶠ x in l, ∀ n ≤ N, hist (fun h => (T i x h).ans κ) n = hist (fun h => (T₀ i h).ans κ) n := by
  obtain ⟨κ, hκ, hne⟩ := exists_factor (J := I × List Bool) (fun p => (T₀ p.1 p.2).val)
    (fun p => (T₀ p.1 p.2).thr) (fun p => h0 p.1 p.2) ha hab
  have hκ0 : κ ≠ 0 := (ha.trans_lt hκ.1).ne'
  refine ⟨κ, hκ, fun i N H => hist_eventually _ _ N fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H n hn
  set h := hist (fun h => (T₀ i h).ans κ) n
  have hlim : Tendsto (fun x => (T i x h).lim κ) l (𝓝 ((T₀ i h).lim κ)) := by
    have h4 : Tendsto (fun x => if (T₀ i h).up then (T i x h).thr / κ else κ * (T i x h).thr) l
        (𝓝 ((T₀ i h).lim κ)) := by
      unfold Test.lim
      split_ifs
      · exact h2.div_const κ
      · exact h2.const_mul κ
    refine h4.congr' ?_
    filter_upwards [h3] with x hx
    unfold Test.lim; rw [hx]
  have hne' : (T₀ i h).val ≠ (T₀ i h).lim κ := by
    unfold Test.lim
    split_ifs
    · exact (hne (i, h)).2
    · exact (hne (i, h)).1
  filter_upwards [le_iff_eventually h1 hlim hne'] with x hx
  exact decide_eq_decide.2 hx

/-! ## Rounded sizes -/

/-- An integer part is eventually constant if its argument does not converge to an integer. -/
theorem ceil_eventually {X : Type*} {l : Filter X} {f : X → ℝ} {f₀ : ℝ} (hf : Tendsto f l (𝓝 f₀))
    (h : ∀ z : ℤ, f₀ ≠ z) : ∀ᶠ x in l, ⌈f x⌉ = ⌈f₀⌉ := by
  have h1 : ((⌈f₀⌉ - 1 : ℤ) : ℝ) < f₀ := by have := Int.ceil_lt_add_one f₀; push_cast; linarith
  have h2 : f₀ < ⌈f₀⌉ := lt_of_le_of_ne (Int.le_ceil _) (h _)
  filter_upwards [hf.eventually_const_lt h1, hf.eventually_lt_const h2] with x h3 h4
  rw [Int.ceil_eq_iff]
  exact ⟨by push_cast at h3; exact h3, h4.le⟩

/-- Also if the argument is an integer in the limit, but is approached from below (clock of stage `0`). -/
theorem ceil_eventually_left {X : Type*} {l : Filter X} {f : X → ℝ} {f₀ : ℝ} (hf : Tendsto f l (𝓝 f₀))
    (h : ∀ᶠ x in l, f x ≤ f₀) : ∀ᶠ x in l, ⌈f x⌉ = ⌈f₀⌉ := by
  have h1 : ((⌈f₀⌉ - 1 : ℤ) : ℝ) < f₀ := by have := Int.ceil_lt_add_one f₀; push_cast; linarith
  filter_upwards [hf.eventually_const_lt h1, h] with x h3 h4
  rw [Int.ceil_eq_iff]
  exact ⟨by push_cast at h3; exact h3, h4.trans (Int.le_ceil _)⟩

/-- From above the value is eventually constant too, but may be the next integer. -/
theorem ceil_eventually_right {X : Type*} {l : Filter X} {f : X → ℝ} {f₀ : ℝ} (hf : Tendsto f l (𝓝 f₀))
    (h : ∀ᶠ x in l, f₀ < f x) : ∀ᶠ x in l, ⌈f x⌉ = ⌊f₀⌋ + 1 := by
  filter_upwards [hf.eventually_lt_const (Int.lt_floor_add_one f₀), h] with x h3 h4
  rw [Int.ceil_eq_iff]
  push_cast
  exact ⟨by linarith [Int.floor_le f₀], h3.le⟩

/-- An injective size takes integer values at countably many parameters only. -/
theorem countable_ties_of_injOn {f : ℝ → ℝ} {s : Set ℝ} (hf : InjOn f s) :
    {q ∈ s | ∃ z : ℤ, f q = z}.Countable := by
  have h1 : (range ((↑) : ℤ → ℝ)).Countable := countable_range _
  refine Set.MapsTo.countable_of_injOn (f := f) (t := range ((↑) : ℤ → ℝ)) ?_
    (hf.mono fun q hq => hq.1) h1
  rintro q ⟨-, z, hz⟩
  exact ⟨z, hz.symm⟩

/-- The least index with a property is eventually constant, if each of the finitely many tests is. -/
theorem find_eventually {X : Type*} {l : Filter X} (p : X → ℕ → Prop) (p₀ : ℕ → Prop) (h₀ : ∃ k, p₀ k)
    (h : ∀ k, ∀ᶠ x in l, (p x k ↔ p₀ k)) :
    ∃ k, p₀ k ∧ (∀ j < k, ¬ p₀ j) ∧ ∀ᶠ x in l, p x k ∧ ∀ j < k, ¬ p x j := by
  classical
  refine ⟨Nat.find h₀, Nat.find_spec h₀, fun j hj => Nat.find_min h₀ hj, ?_⟩
  have h1 : ∀ᶠ x in l, ∀ j ∈ Finset.range (Nat.find h₀ + 1), (p x j ↔ p₀ j) :=
    (Finset.eventually_all _).2 fun j _ => h j
  filter_upwards [h1] with x hx
  refine ⟨(hx _ (Finset.self_mem_range_succ _)).2 (Nat.find_spec h₀), fun j hj hp => ?_⟩
  exact Nat.find_min h₀ hj ((hx j (Finset.mem_range.2 (hj.trans (Nat.lt_succ_self _)))).1 hp)

/-! ## Greedy cuts on a mesh -/

section Greedy

variable (P : ℝ → ℝ → Prop) (x : ℕ → ℝ) (m : ℕ)

open Classical in
/-- Largest admissible right end for the left end `x i`. -/
noncomputable def gstep (i : ℕ) : ℕ :=
  if i < m then Nat.findGreatest (fun j => i < j ∧ P (x i) (x j)) m else m

/-- Indices of the greedy cuts. -/
noncomputable def gidx : ℕ → ℕ
  | 0 => 0
  | k + 1 => gstep P x m (gidx k)

variable {P x m}

lemma gstep_spec (hcell : ∀ k < m, P (x k) (x (k + 1))) {i : ℕ} (hi : i < m) :
    i < gstep P x m i ∧ gstep P x m i ≤ m ∧ P (x i) (x (gstep P x m i)) ∧
      (gstep P x m i < m → ¬ P (x i) (x (gstep P x m i + 1))) := by
  classical
  unfold gstep
  rw [ite_eq_left hi]
  have h1 := Nat.findGreatest_spec (P := fun j => i < j ∧ P (x i) (x j)) (Nat.succ_le_of_lt hi)
    ⟨Nat.lt_succ_self i, hcell i hi⟩
  refine ⟨h1.1, Nat.findGreatest_le m, h1.2, fun h2 h3 => ?_⟩
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (Nat.succ_le_of_lt h2)
    ⟨h1.1.trans (Nat.lt_succ_self _), h3⟩

lemma gidx_le (hcell : ∀ k < m, P (x k) (x (k + 1))) (k : ℕ) : gidx P x m k ≤ m := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    change gstep P x m (gidx P x m k) ≤ m
    by_cases h : gidx P x m k < m
    · exact (gstep_spec hcell h).2.1
    · unfold gstep; rw [ite_eq_right h]

/-- **Greedy cuts.**  `P` passes to smaller intervals and holds on the cells of the mesh `x 0 < … < x m`.
Then the greedy cuts reach `x m`, `P` holds between consecutive cuts, and if `S` is any finite set such that
`P` holds on every interval free of `S`, at most `3 |S| + 1` steps are needed. -/
theorem greedy_cuts (hx : StrictMono x) (hcell : ∀ k < m, P (x k) (x (k + 1)))
    (S : Finset ℝ) (hS : ∀ a b, x 0 ≤ a → a ≤ b → b ≤ x m → (∀ s ∈ S, s ∉ Icc a b) → P a b) :
    gidx P x m (3 * S.card + 1) = m ∧
      ∀ k, gidx P x m k < m → gidx P x m k < gidx P x m (k + 1) ∧
        P (x (gidx P x m k)) (x (gidx P x m (k + 1))) := by
  have hstep : ∀ k, gidx P x m k < m → gidx P x m k < gidx P x m (k + 1) ∧
      P (x (gidx P x m k)) (x (gidx P x m (k + 1))) ∧
      (gidx P x m (k + 1) < m → ¬ P (x (gidx P x m k)) (x (gidx P x m (k + 1) + 1))) := fun k hk =>
    let h := gstep_spec hcell hk; ⟨h.1, h.2.2.1, h.2.2.2⟩
  refine ⟨?_, fun k hk => ⟨(hstep k hk).1, (hstep k hk).2.1⟩⟩
  have hmono : Monotone (gidx P x m) := monotone_nat_of_le_succ fun k => by
    by_cases h : gidx P x m k < m
    · exact (hstep k h).1.le
    · change _ ≤ gstep P x m (gidx P x m k)
      unfold gstep; rw [ite_eq_right h]; exact gidx_le hcell k
  by_contra hne
  have hlt : gidx P x m (3 * S.card + 1) < m := lt_of_le_of_ne (gidx_le hcell _) hne
  have hl : ∀ k ≤ 3 * S.card + 1, gidx P x m k < m := fun k hk => (hmono hk).trans_lt hlt
  have hex : ∀ j : ℕ, ∃ s, j ≤ S.card → s ∈ S ∧ x (gidx P x m (3 * j)) ≤ s ∧
      s ≤ x (gidx P x m (3 * j + 2)) := fun j => by
    by_cases hj : j ≤ S.card
    swap
    · exact ⟨0, fun h => absurd h hj⟩
    have h1 := hl (3 * j) (by omega)
    have h2 := hl (3 * j + 1) (by omega)
    have h3 := (hstep _ h1).2.2 h2
    have h4 := (hstep _ h2).1
    by_contra hc
    push Not at hc
    refine h3 (hS _ _ (hx.monotone (Nat.zero_le _)) (hx.monotone ?_) (hx.monotone h2) ?_)
    · exact (hstep _ h1).1.le.trans (Nat.le_succ _)
    · intro s hs hsI
      exact absurd (hsI.2.trans (hx.monotone h4)) (not_le.2 ((hc s).2 hs hsI.1))
  choose s hs using hex
  have hslt : ∀ i j, i < j → j ≤ S.card → s i < s j := fun i j hij hj => by
    have h1 := (hs i (hij.le.trans hj)).2.2
    have h2 := (hs j hj).2.1
    have h3 := (hstep (3 * i + 2) (hl _ (by omega))).1
    exact h1.trans_lt ((hx (h3.trans_le (hmono (by omega)))).trans_le h2)
  have hcard : (Finset.range (S.card + 1)).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn s (fun j hj => ?_) ?_
    · exact (hs j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).1
    · intro i hi j hj hij
      have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hj' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (hslt i j h hj').ne
      · exact h
      · exact absurd hij (hslt j i h hi').ne'
  rw [Finset.card_range] at hcard
  omega

end Greedy

/-! ## Geometric grid for the score parameters -/

/-- First grid point at which a score reaches the threshold: the score there is at most `c / r`, if one step
of the grid raises it at most by the factor `1 / r`. -/
theorem grid_step {ι : Type*} (f : ℕ → ι → ℝ) {r c : ℝ} (hr : 0 < r) (h0 : ∀ i, f 0 i < c)
    (hstep : ∀ k i, f (k + 1) i ≤ f k i / r) (hex : ∃ k i, c ≤ f k i) :
    ∃ k, (∃ i, c ≤ f k i) ∧ (∀ j < k, ∀ i, f j i < c) ∧ ∀ i, f k i ≤ c / r := by
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj i => ?_, fun i => ?_⟩
  · exact not_le.1 fun h => Nat.find_min hex hj ⟨i, h⟩
  · obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
      obtain ⟨i, hi⟩ := Nat.find_spec hex
      rw [h] at hi
      exact absurd hi (not_le.2 (h0 i))
    have h1 : f n i < c := not_le.1 fun h => Nat.find_min hex (by omega : n < Nat.find hex) ⟨i, h⟩
    rw [hn]
    exact (hstep n i).trans (div_le_div_of_nonneg_right h1.le hr.le)

end Anderson3D.PrefixLemma

#print axioms Anderson3D.PrefixLemma.run_eventually
#print axioms Anderson3D.PrefixLemma.greedy_cuts
#print axioms Anderson3D.PrefixLemma.find_eventually
#print axioms Anderson3D.PrefixLemma.grid_step
#print axioms Anderson3D.PrefixLemma.ceil_eventually_right
#print axioms Anderson3D.PrefixLemma.countable_ties_of_injOn
