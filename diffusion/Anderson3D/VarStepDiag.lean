import Anderson3D.VarStepBaire

/-!
# Countably many constants at once

At each step `q` of a large set `Q` there is a bound for each of countably many constants (one for every finite list of
shapes, for instance). In general no sequence of bounds `N 0, N 1, ...` serves a large set of steps for all constants together:
the steps which have a given sequence as bounds may form a nowhere dense set. But for runs whose steps tend to `q*` each constant
has to be bounded from some run on only, and this holds.

* `Fat.exists_diag` : for every `x` in the interval outside one meagre set there is a part `Q'` of `Q`, still non-meagre in every
  open part of the whole interval, such that each constant has one bound on the points of `Q'` near `x`.
* `bounded_along` : along a sequence in `Q'` which tends to `x`, each constant has one bound for all terms.
-/

namespace Anderson3D.VarStep

open Set Filter Topology

section Lists

variable (Q I : Set ℝ) (P : ℕ → ℕ → ℝ → Prop)

/-- Steps with the bounds in the list; the last constant comes first. -/
def lset : List ℕ → Set ℝ
  | [] => Q
  | n :: l => lset l ∩ {q | P l.length n q}

/-- Points with an interval around them where these steps form a large set. -/
def lopen (l : List ℕ) : Set ℝ := {y | ∃ a b : ℝ, y ∈ Ioo a b ∧ Icc a b ⊆ I ∧ Fat (lset Q P l) (Ioo a b)}

lemma lopen_isOpen (l : List ℕ) : IsOpen (lopen Q I P l) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨a, b, h1, h2, h3⟩
  exact mem_of_superset (isOpen_Ioo.mem_nhds h1) fun z hz => ⟨a, b, hz, h2, h3⟩

variable {Q I P}

lemma lset_sub (l : List ℕ) : lset Q P l ⊆ Q := by
  induction l with
  | nil => exact le_rfl
  | cons n l ih => exact inter_subset_left.trans ih

lemma lopen_meagre (hP : ∀ q ∈ Q, ∀ i, ∃ N, P i N q) (l : List ℕ) :
    IsMeagre (lopen Q I P l \ ⋃ n, lopen Q I P (n :: l)) := by
  set W := ⋃ n, lopen Q I P (n :: l) with hW
  have hWo : IsOpen W := isOpen_iUnion fun n => lopen_isOpen Q I P (n :: l)
  have h2 : lopen Q I P l ⊆ closure W := by
    rintro y ⟨a, b, h1, h2, h3⟩
    rw [mem_closure_iff]
    intro O hO hyO
    obtain ⟨n, a', b', k1, k2, k3⟩ := (h3.mono_right (inter_subset_right (s := O))).refine
      (hO.inter isOpen_Ioo) ⟨y, hyO, h1⟩ (A := fun n => {q | P l.length n q})
      fun q hq => mem_iUnion.2 (hP q (lset_sub l hq) l.length)
    have hm : (a' + b') / 2 ∈ Ioo a' b' := ⟨by linarith, by linarith⟩
    exact ⟨(a' + b') / 2, (k2 (Ioo_subset_Icc_self hm)).1, mem_iUnion.2 ⟨n, a', b', hm,
      (k2.trans inter_subset_right).trans (Ioo_subset_Icc_self.trans h2), k3⟩⟩
  have h3 : IsNowhereDense (closure W \ W) := by
    have hcl : IsClosed (closure W \ W) := isClosed_closure.sdiff hWo
    rw [IsNowhereDense, hcl.closure_eq, interior_eq_empty_iff_dense_compl, dense_iff_inter_open]
    intro O hO ⟨y, hy⟩
    by_cases hyW : y ∈ closure W
    · obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hyW O hO hy
      exact ⟨z, hz1, fun hz => hz.2 hz2⟩
    · exact ⟨y, hy, fun hz => hyW hz.1⟩
  refine h3.isMeagre.mono fun x hx => ?_
  exact ⟨h2 hx.1, hx.2⟩

end Lists

/-- Bounds for the first constants on shrinking intervals around `x`, one sequence of bounds. -/
lemma Fat.exists_bounds {Q I : Set ℝ} (hF : Fat Q I) (hI : IsOpen I) {P : ℕ → ℕ → ℝ → Prop}
    (hP : ∀ q ∈ Q, ∀ i, ∃ N, P i N q) :
    ∃ M : Set ℝ, IsMeagre M ∧ ∀ x ∈ I, x ∉ M → ∃ (N : ℕ → ℕ) (δ : ℕ → ℝ), (∀ k, 0 < δ k) ∧ Antitone δ ∧
      (∀ k, δ k ≤ 1 / ((k : ℝ) + 1)) ∧
      ∀ k, Fat {q | q ∈ Q ∧ ∀ j ≤ k, P j (N j) q} (Ioo (x - δ k) (x + δ k)) := by
  refine ⟨⋃ l, lopen Q I P l \ ⋃ n, lopen Q I P (n :: l), isMeagre_iUnion (lopen_meagre hP), fun x hx hM => ?_⟩
  have h0 : x ∈ lopen Q I P [] := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hI x hx
    have hs : Icc (x - ε / 2) (x + ε / 2) ⊆ I := fun y hy => hb (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    exact ⟨x - ε / 2, x + ε / 2, ⟨by linarith, by linarith⟩, hs, hF.mono_right (Ioo_subset_Icc_self.trans hs)⟩
  have step : ∀ l, x ∈ lopen Q I P l → ∃ n, x ∈ lopen Q I P (n :: l) := fun l hl => by
    by_contra hc
    exact hM (mem_iUnion.2 ⟨l, hl, fun h => hc (mem_iUnion.1 h)⟩)
  choose! nx hnx using step
  let L : ℕ → List ℕ := fun k => Nat.rec (motive := fun _ => List ℕ) [] (fun _ l => nx l :: l) k
  have hL : ∀ k, L (k + 1) = nx (L k) :: L k := fun _ => rfl
  have hlen : ∀ k, (L k).length = k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [hL, List.length_cons, ih]
  have hxL : ∀ k, x ∈ lopen Q I P (L k) := fun k => by
    induction k with
    | zero => exact h0
    | succ k ih => rw [hL]; exact hnx _ ih
  have hset : ∀ k, lset Q P (L k) ⊆ {q | q ∈ Q ∧ ∀ j < k, P j (nx (L j)) q} := fun k => by
    induction k with
    | zero => exact fun q hq => ⟨hq, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ k ih =>
      rintro q ⟨h1, h2⟩
      refine ⟨(ih h1).1, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact (ih h1).2 j h
      · rw [hlen] at h2; exact h2
  have he : ∀ k : ℕ, ∃ e : ℝ, 0 < e ∧ e ≤ 1 / ((k : ℝ) + 1) ∧ Fat (lset Q P (L (k + 1))) (Ioo (x - e) (x + e)) := fun k => by
    obtain ⟨a, b, h1, -, h3⟩ := hxL (k + 1)
    refine ⟨min (1 / ((k : ℝ) + 1)) (min (x - a) (b - x)),
      lt_min Nat.one_div_pos_of_nat (lt_min (sub_pos.2 h1.1) (sub_pos.2 h1.2)), min_le_left _ _, h3.mono_right fun y hy => ?_⟩
    have e1 := (min_le_right (1 / ((k : ℝ) + 1)) (min (x - a) (b - x))).trans (min_le_left _ _)
    have e2 := (min_le_right (1 / ((k : ℝ) + 1)) (min (x - a) (b - x))).trans (min_le_right _ _)
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  choose e he0 he1 he2 using he
  let δ : ℕ → ℝ := fun k => Nat.rec (motive := fun _ => ℝ) (e 0) (fun k d => min d (e (k + 1))) k
  have hδ : ∀ k, δ (k + 1) = min (δ k) (e (k + 1)) := fun _ => rfl
  have hδe : ∀ k : ℕ, δ k ≤ e k := fun k => by
    cases k with
    | zero => exact le_rfl
    | succ k => rw [hδ]; exact min_le_right _ _
  refine ⟨fun j => nx (L j), δ, fun k => ?_, antitone_nat_of_succ_le fun k => by rw [hδ]; exact min_le_left _ _,
    fun k => (hδe k).trans (he1 k), fun k => ?_⟩
  · induction k with
    | zero => exact he0 0
    | succ k ih => rw [hδ]; exact lt_min ih (he0 _)
  · refine ((he2 k).mono_left fun q hq => ?_).mono_right
      (Ioo_subset_Ioo (by linarith [hδe k]) (by linarith [hδe k]))
    exact ⟨(hset (k + 1) hq).1, fun j hj => (hset (k + 1) hq).2 j (Nat.lt_succ_of_le hj)⟩

/-- **Countably many bounds near one point.** The part `Q'` is large in the whole interval, and near `x` each constant is
bounded on it. The set `M` is meagre and depends on `Q`, `I`, `P` only. -/
theorem Fat.exists_diag {Q I : Set ℝ} (hF : Fat Q I) (hI : IsOpen I) {P : ℕ → ℕ → ℝ → Prop}
    (hP : ∀ q ∈ Q, ∀ i, ∃ N, P i N q) :
    ∃ M : Set ℝ, IsMeagre M ∧ ∀ x ∈ I, x ∉ M → ∃ Q' ⊆ Q, Fat Q' I ∧
      ∀ i, ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ Q', |q - x| < δ → P i N q := by
  obtain ⟨M, hM, H⟩ := hF.exists_bounds hI hP
  refine ⟨M, hM, fun x hx hxM => ?_⟩
  obtain ⟨N, δ, h0, h1, h2, h3⟩ := H x hx hxM
  refine ⟨{q | q ∈ Q ∧ ∀ j, |q - x| < δ j → P j (N j) q}, fun q hq => hq.1, fun U hU hne hUI hm => ?_,
    fun i => ⟨N i, δ i, h0 i, fun q hq h => hq.2 i h⟩⟩
  -- a point of `U` which is not `x` and not on the boundary of one of the intervals
  obtain ⟨y, hyU, hyx, hyδ⟩ : ∃ y ∈ U, y ≠ x ∧ ∀ j, |y - x| ≠ δ j := by
    have hc : ({x} ∪ ⋃ j, ({x + δ j, x - δ j} : Set ℝ)).Countable :=
      (countable_singleton x).union (countable_iUnion fun j => (countable_singleton _).insert _)
    obtain ⟨y, hy⟩ : (U \ ({x} ∪ ⋃ j, ({x + δ j, x - δ j} : Set ℝ))).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h
      refine not_isMeagre_of_isOpen hU hne ((isMeagre_countable hc).mono (sdiff_eq_empty.1 h))
    refine ⟨y, hy.1, fun h => hy.2 (Or.inl h), fun j h => hy.2 (Or.inr (mem_iUnion.2 ⟨j, ?_⟩))⟩
    rcases abs_eq (h0 j).le |>.1 h with h | h
    · left; linarith
    · right; rw [mem_singleton_iff]; linarith
  have hex : ∃ k, δ k < |y - x| := by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 hyx))
    exact ⟨k, (h2 k).trans_lt hk⟩
  classical
  have hcont : Continuous fun q : ℝ => |q - x| := by fun_prop
  have hfar : ∀ {k q}, δ k < |q - x| → ∀ j, |q - x| < δ j → j < k := fun {k q} hk j hj => by
    by_contra h
    exact absurd (hj.trans_le (h1 (not_lt.1 h))) (not_lt.2 hk.le)
  rcases hk : Nat.find hex with _ | k
  · have hy0 : δ 0 < |y - x| := hk ▸ Nat.find_spec hex
    refine hF (U ∩ {q | δ 0 < |q - x|}) (hU.inter (isOpen_lt continuous_const hcont)) ⟨y, hyU, hy0⟩
      (inter_subset_left.trans hUI) (hm.mono fun q hq => ?_)
    refine ⟨⟨hq.1, fun j hj => ?_⟩, hq.2.1⟩
    exact absurd (hfar (k := 0) hq.2.2 j hj) (Nat.not_lt_zero j)
  · have hy0 : δ (k + 1) < |y - x| := hk ▸ Nat.find_spec hex
    have hy1 : |y - x| < δ k := lt_of_le_of_ne (not_lt.1 (Nat.find_min hex (by omega))) (hyδ k)
    refine h3 k (U ∩ {q | δ (k + 1) < |q - x| ∧ |q - x| < δ k})
      (hU.inter ((isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const))) ⟨y, hyU, hy0, hy1⟩
      (fun q hq => ?_) (hm.mono fun q hq => ?_)
    · have := abs_lt.1 hq.2.2
      exact ⟨by linarith, by linarith⟩
    · exact ⟨⟨hq.1.1, fun j hj => hq.1.2 j (Nat.lt_succ_iff.1 (hfar hq.2.2.1 j hj))⟩, hq.2.1⟩

/-- Along a sequence of `Q'` with limit `x`, each constant has one bound for all terms. -/
lemma bounded_along {Q' : Set ℝ} {x : ℝ} {P : ℕ → ℝ → Prop} (hmono : ∀ {N N' : ℕ} {q : ℝ}, N ≤ N' → P N q → P N' q)
    (hP : ∀ q ∈ Q', ∃ N, P N q) {N : ℕ} {δ : ℝ} (hδ : 0 < δ) (h : ∀ q ∈ Q', |q - x| < δ → P N q)
    {q : ℕ → ℝ} (hq : ∀ n, q n ∈ Q') (hlim : Tendsto q atTop (𝓝 x)) : ∃ N', ∀ n, P N' (q n) := by
  obtain ⟨n₀, h0⟩ := eventually_atTop.1 (hlim.eventually (Metric.ball_mem_nhds x hδ))
  choose K hK using fun n => hP (q n) (hq n)
  refine ⟨N + ∑ n ∈ Finset.range n₀, K n, fun n => ?_⟩
  rcases le_or_gt n₀ n with hn | hn
  · have := h0 n hn
    rw [Real.dist_eq] at this
    exact hmono (Nat.le_add_right _ _) (h _ (hq n) this)
  · exact hmono ((Finset.single_le_sum (f := K) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)).trans
      (Nat.le_add_left _ _)) (hK n)

end Anderson3D.VarStep
