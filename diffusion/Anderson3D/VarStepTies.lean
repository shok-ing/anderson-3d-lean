import Anderson3D.PrefixTreeInst
import Anderson3D.VarStepBaire

/-!
# The excluded steps and the excluded factors depend on nothing that is chosen later

The run compares integers with sizes that depend on the clock, and it compares recorded numbers with thresholds that carry the
factor `κ`. A comparison is stable along a sequence of horizons if its two sides differ in the limit.

* `Size` : the forms of the clock-dependent sizes: `C t^(-p) / q^e` and `A log (B / t)`.
* `exists_avoid_q` : for given `σ` and countably many sizes there is a countable set `E` of steps, such that for every `q* ∉ E`,
  every stage `j` and **every** family of horizons with `q → q*`, `m → ∞`, the rounded sizes, and all their comparisons with
  integers, are eventually constant, and so is the comparison `t^a < λ`. The constants of the estimates, the numbers of stages
  and the volumes come after `E`.
* `horLim q*` : the approach of `(q, m, L)` to the limit; `exists_avoid_kappa` : for countably many quantities which are tame
  for this approach there is a countable set `T` of factors, and a factor in `(15/16, 1)` outside `T`; for every factor outside
  `T` the limits exist and are the same for **every** sequence of horizons with `q → q*`, `m → ∞`, `L → ∞`.
* `Tree.exists_avoid_kappa` : the same for countably many decision trees whose tested numbers converge.
* `exists_step_avoid` : an interval has a step outside a meagre set and a countable set.

That the quantities of the actual run are tame is a hypothesis here; it is the part of the prefix argument.
-/

namespace Anderson3D.VarStep

open Set Filter Topology
open AndersonTools Anderson3D.PrefixTree

noncomputable section

/-- Forms of the clock-dependent sizes in the rules. -/
inductive Size
  | pow (C p : ℝ) (e : ℕ)
  | log (A B : ℝ)

namespace Size

/-- Value at the step `q` and the clock `t`. -/
def eval : Size → ℝ → ℝ → ℝ
  | pow C p e, q, t => C * t ^ (-p) / q ^ e
  | log A B, _, t => A * Real.log (B / t)

/-- The parameters are positive. -/
def Pos : Size → Prop
  | pow C p _ => 0 < C ∧ 0 < p
  | log A B => 0 < A ∧ 0 < B

/-- The size contains the step itself. -/
def HasStep : Size → Prop
  | pow _ _ e => 0 < e
  | log _ _ => False

variable {r : Size}

lemma tendsto_eval (r : Size) (hr : r.Pos) {X : Type*} {l : Filter X} {q t : X → ℝ} {q₀ t₀ : ℝ} (hq : Tendsto q l (𝓝 q₀))
    (ht : Tendsto t l (𝓝 t₀)) (h0 : 0 < q₀) (h1 : 0 < t₀) :
    Tendsto (fun x => r.eval (q x) (t x)) l (𝓝 (r.eval q₀ t₀)) := by
  cases r with
  | pow C p e =>
    exact ((ht.rpow_const (Or.inl h1.ne')).const_mul C).div (hq.pow e) (pow_pos h0 e).ne'
  | log A B =>
    exact ((tendsto_const_nhds.div ht h1.ne').log (div_pos hr.2 h1).ne').const_mul A

/-- Smaller clock, larger size; the step also counts if it occurs. -/
lemma eval_lt (r : Size) (hr : r.Pos) {q q' t t' : ℝ} (h0 : 0 < q) (hq : q ≤ q') (h1 : 0 < t) (ht : t ≤ t')
    (h : t < t' ∨ (q < q' ∧ r.HasStep)) : r.eval q' t' < r.eval q t := by
  cases r with
  | pow C p e =>
    have ht' : 0 < t' := h1.trans_le ht
    have hq' : 0 < q' := h0.trans_le hq
    have a1 : C * t' ^ (-p) ≤ C * t ^ (-p) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h1 ht (neg_nonpos.2 hr.2.le)) hr.1.le
    have a2 : q ^ e ≤ q' ^ e := pow_le_pow_left₀ h0.le hq e
    have a0 : 0 < C * t' ^ (-p) := mul_pos hr.1 (Real.rpow_pos_of_pos ht' _)
    have a3 := pow_pos h0 e
    have a4 := pow_pos hq' e
    change C * t' ^ (-p) / q' ^ e < C * t ^ (-p) / q ^ e
    rcases h with h | ⟨h, he⟩
    · have a5 : C * t' ^ (-p) < C * t ^ (-p) :=
        mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg h1 h (neg_lt_zero.2 hr.2)) hr.1
      calc _ ≤ C * t' ^ (-p) / q ^ e := div_le_div_of_nonneg_left a0.le a3 a2
        _ < _ := div_lt_div_of_pos_right a5 a3
    · have a5 : q ^ e < q' ^ e := pow_lt_pow_left₀ h h0.le (Nat.pos_iff_ne_zero.1 he)
      calc _ < C * t' ^ (-p) / q ^ e := div_lt_div_of_pos_left a0 a3 a5
        _ ≤ _ := div_le_div_of_nonneg_right a1 a3.le
  | log A B =>
    rcases h with h | ⟨-, h⟩
    · exact mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos hr.2 (h1.trans h)) (div_lt_div_of_pos_left hr.2 h1 h)) hr.1
    · exact h.elim

/-- The limit of the size at stage `j`, as a function of the step. -/
def lim (r : Size) (σ : ℝ) (j : ℕ) (q : ℝ) : ℝ := r.eval q (σ ^ 2 * q ^ j)

lemma lim_strictAnti (hr : r.Pos) {σ : ℝ} (hσ : 0 < σ) {j : ℕ} (h : 0 < j ∨ r.HasStep) :
    StrictAntiOn (r.lim σ j) (Ioo 0 1) := fun q hq q' hq' hlt => by
  have hs : 0 < σ ^ 2 := by positivity
  refine eval_lt r hr hq.1 hlt.le (mul_pos hs (pow_pos hq.1 j))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.1.le hlt.le j) hs.le) ?_
  rcases h with h | h
  · exact Or.inl (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hq.1.le (Nat.pos_iff_ne_zero.1 h)) hs)
  · exact Or.inr ⟨hlt, h⟩

open Classical in
/-- **Steps excluded for one size at one stage**: the limit is an integer. Nothing is excluded at stage `0` for a size without the
step, because the clock of stage `0` comes down to its limit. -/
def ties (r : Size) (σ : ℝ) (j : ℕ) : Set ℝ :=
  if 0 < j ∨ r.HasStep then {q ∈ Ioo (0 : ℝ) 1 | ∃ z : ℤ, r.lim σ j q = z} else ∅

lemma ties_countable (hr : r.Pos) {σ : ℝ} (hσ : 0 < σ) (j : ℕ) : (r.ties σ j).Countable := by
  unfold ties
  split_ifs with h
  · exact PrefixLemma.countable_ties_of_injOn (lim_strictAnti hr hσ h).injOn
  · exact countable_empty

end Size

section Rounding

variable {X : Type*} {l : Filter X} {f : X → ℝ} {f₀ : ℝ}

/-- Both roundings are constant near a limit which is not an integer, or is approached from below. -/
lemma round_eventually (hf : Tendsto f l (𝓝 f₀)) (h : (∀ z : ℤ, f₀ ≠ z) ∨ ∀ᶠ x in l, f x < f₀) :
    ∃ c d : ℤ, ∀ᶠ x in l, ⌈f x⌉ = c ∧ ⌊f x⌋ = d := by
  rcases h with h | h
  · refine ⟨⌈f₀⌉, ⌊f₀⌋, (PrefixLemma.ceil_eventually hf h).and ?_⟩
    have h2 : (⌊f₀⌋ : ℝ) < f₀ := lt_of_le_of_ne (Int.floor_le _) (h _).symm
    filter_upwards [hf.eventually_const_lt h2, hf.eventually_lt_const (Int.lt_floor_add_one f₀)] with x h3 h4
    exact Int.floor_eq_iff.2 ⟨h3.le, h4⟩
  · refine ⟨⌈f₀⌉, ⌈f₀⌉ - 1, (PrefixLemma.ceil_eventually_left hf (h.mono fun _ hx => hx.le)).and ?_⟩
    have h1 : ((⌈f₀⌉ - 1 : ℤ) : ℝ) < f₀ := by have := Int.ceil_lt_add_one f₀; push_cast; linarith
    filter_upwards [hf.eventually_const_lt h1, h] with x h3 h4
    refine Int.floor_eq_iff.2 ⟨h3.le, ?_⟩
    push_cast
    linarith [Int.le_ceil f₀]

/-- The two roundings decide all comparisons with integers. -/
lemma compare_of_round {y : ℝ} {c d : ℤ} (h : ⌈y⌉ = c ∧ ⌊y⌋ = d) (n : ℤ) :
    ((n : ℝ) ≤ y ↔ n ≤ d) ∧ (y ≤ n ↔ c ≤ n) ∧ ((n : ℝ) < y ↔ n < c) ∧ (y < n ↔ d < n) := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨Int.le_floor.symm, Int.ceil_le.symm, Int.lt_ceil.symm, Int.floor_lt.symm⟩

end Rounding

/-- Limit of the clock along horizons with `q → q*` and `m → ∞`. -/
lemma clock_tendsto {X : Type*} {l : Filter X} {q : X → ℝ} {m : X → ℕ} {qs : ℝ} (σ : ℝ) (h : qs ∈ Ioo (0 : ℝ) 1)
    (hq : Tendsto q l (𝓝 qs)) (hm : Tendsto m l atTop) : Tendsto (fun x => q x ^ m x) l (𝓝 0) ∧
      ∀ j, Tendsto (fun x => Replay.clockM σ (q x) (m x) j) l (𝓝 (σ ^ 2 * qs ^ j)) := by
  have h2 : Tendsto (fun x => q x ^ m x) l (𝓝 0) := by
    obtain ⟨ρ, hρ, hρ1⟩ := exists_between h.2
    refine squeeze_zero' ((hq.eventually_const_lt h.1).mono fun x hx => pow_nonneg hx.le _)
      (((hq.eventually_const_lt h.1).and (hq.eventually_lt_const hρ)).mono fun x hx =>
        pow_le_pow_left₀ hx.1.le hx.2.le _) ((tendsto_pow_atTop_nhds_zero_of_lt_one (h.1.trans hρ).le hρ1).comp hm)
  exact ⟨h2, fun j => tendsto_clockM σ hq h2 j⟩

/-- **One size at one stage.** -/
theorem Size.round_stable (r : Size) (hr : r.Pos) {σ : ℝ} (hσ : 0 < σ) {j : ℕ} {qs : ℝ} (h : qs ∈ Ioo (0 : ℝ) 1)
    (hn : qs ∉ r.ties σ j) {X : Type*} {l : Filter X} {q : X → ℝ} {m : X → ℕ} (hq : Tendsto q l (𝓝 qs)) (hm : Tendsto m l atTop) :
    ∃ c d : ℤ, ∀ᶠ x in l, ⌈r.eval (q x) (Replay.clockM σ (q x) (m x) j)⌉ = c ∧
      ⌊r.eval (q x) (Replay.clockM σ (q x) (m x) j)⌋ = d := by
  have hs : 0 < σ ^ 2 := by positivity
  obtain ⟨h1, h2⟩ := clock_tendsto σ h hq hm
  refine round_eventually (r.tendsto_eval hr hq (h2 j) h.1 (mul_pos hs (pow_pos h.1 j))) ?_
  by_cases hc : 0 < j ∨ r.HasStep
  · left
    intro z hz
    refine hn ?_
    unfold Size.ties
    rw [ite_eq_left hc]
    exact ⟨h, z, hz⟩
  · right
    push Not at hc
    obtain ⟨h3, h4⟩ := hc
    obtain rfl : j = 0 := by omega
    filter_upwards [hq.eventually_const_lt h.1, hq.eventually_lt_const h.2, hm.eventually_gt_atTop 0] with x a1 a2 a3
    have b1 : 0 < q x ^ m x := pow_pos a1 _
    have b2 : q x ^ m x < 1 := pow_lt_one₀ a1.le a2 (Nat.pos_iff_ne_zero.1 a3)
    have b3 : σ ^ 2 * qs ^ 0 < Replay.clockM σ (q x) (m x) 0 := by
      unfold Replay.clockM Replay.lambdaSq
      rw [pow_zero, pow_zero, mul_one, mul_one, lt_div_iff₀ (by linarith)]
      nlinarith
    have b4 : r.eval qs (Replay.clockM σ (q x) (m x) 0) = r.eval (q x) (Replay.clockM σ (q x) (m x) 0) := by
      cases r with
      | pow C p e =>
        have he : e = 0 := Nat.eq_zero_of_not_pos h4
        subst he
        simp [Size.eval]
      | log A B => rfl
    rw [← b4]
    exact r.eval_lt hr h.1 le_rfl (by positivity) b3.le (Or.inl b3)

/-- Steps at which `t_j^a` and `λ` agree in the limit. -/
def lateTies (σ a : ℝ) (j : ℕ) : Set ℝ := {q ∈ Ioo (0 : ℝ) 1 | (σ ^ 2 * q ^ j) ^ a = σ}

lemma lateTies_countable {σ a : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (ha0 : 0 < a) (ha : a < 1 / 2) (j : ℕ) :
    (lateTies σ a j).Countable := by
  have hs : 0 < σ ^ 2 := by positivity
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · convert countable_empty
    refine eq_empty_of_forall_notMem fun q hq => ?_
    have h1 : (σ ^ 2 * q ^ 0) ^ a = σ ^ (2 * a) := by
      rw [pow_zero, mul_one, ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ0.le]; norm_num
    have h2 : σ ^ (1 : ℝ) < σ ^ (2 * a) := Real.rpow_lt_rpow_of_exponent_gt hσ0 hσ1 (by linarith)
    rw [Real.rpow_one, ← h1, hq.2] at h2
    exact lt_irrefl _ h2
  · refine Set.Subsingleton.countable fun q hq q' hq' => ?_
    have h1 : StrictMonoOn (fun q : ℝ => (σ ^ 2 * q ^ j) ^ a) (Ioo 0 1) := fun x hx y _ hxy =>
      Real.rpow_lt_rpow (mul_pos hs (pow_pos hx.1 j)).le
        (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.1.le (Nat.pos_iff_ne_zero.1 hj)) hs) ha0
    exact h1.injOn hq.1 hq'.1 (hq.2.trans hq'.2.symm)

/-- **The excluded steps.** For given `σ < 1`, countably many sizes and an exponent `a < 1/2`, there is one countable set `E`. For
every `q* ∉ E` and every family of horizons with `q → q*`, `m → ∞`, at every stage `j`: both roundings of every size are
eventually constant, all its comparisons with integers are eventually constant, uniformly in the integer, and the answer to
`t_j^a < λ` is eventually constant. -/
theorem exists_avoid_q {ι : Type*} [Countable ι] {r : ι → Size} (hr : ∀ i, (r i).Pos) {σ a : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (ha0 : 0 < a) (ha : a < 1 / 2) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ qs ∈ Ioo (0 : ℝ) 1, qs ∉ E →
      ∀ {X : Type} {l : Filter X} {q : X → ℝ} {m : X → ℕ}, Tendsto q l (𝓝 qs) → Tendsto m l atTop → ∀ j : ℕ,
        (∀ i, ∃ c d : ℤ, ∀ᶠ x in l, let y := (r i).eval (q x) (Replay.clockM σ (q x) (m x) j)
          ⌈y⌉ = c ∧ ⌊y⌋ = d ∧
            ∀ n : ℤ, ((n : ℝ) ≤ y ↔ n ≤ d) ∧ (y ≤ n ↔ c ≤ n) ∧ ((n : ℝ) < y ↔ n < c) ∧ (y < n ↔ d < n)) ∧
        ∃ p : Prop, ∀ᶠ x in l, (Replay.clockM σ (q x) (m x) j ^ a < Real.sqrt (Replay.lambdaSq σ (q x) (m x)) ↔ p) := by
  refine ⟨(⋃ i, ⋃ j, (r i).ties σ j) ∪ ⋃ j, lateTies σ a j,
    (countable_iUnion fun i => countable_iUnion fun j => (r i).ties_countable (hr i) hσ0 j).union
      (countable_iUnion fun j => lateTies_countable hσ0 hσ1 ha0 ha j), ?_⟩
  intro qs hqs hn X l q m hq hm j
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hn
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨c, d, h⟩ := (r i).round_stable (hr i) hσ0 hqs (hn.1 i j) hq hm
    exact ⟨c, d, h.mono fun x hx => ⟨hx.1, hx.2, fun n => compare_of_round hx n⟩⟩
  · obtain ⟨h1, h2⟩ := clock_tendsto σ hqs hq hm
    have h3 : Tendsto (fun x => Real.sqrt (Replay.lambdaSq σ (q x) (m x))) l (𝓝 σ) := by
      simpa [Real.sqrt_sq hσ0.le] using (tendsto_lambdaSq σ h1).sqrt
    have hs : 0 < σ ^ 2 * qs ^ j := mul_pos (by positivity) (pow_pos hqs.1 j)
    have h4 := (h2 j).rpow_const (p := a) (Or.inl hs.ne')
    have h5 := PrefixLemma.le_iff_eventually h3 h4 fun h => hn.2 j ⟨hqs, h.symm⟩
    exact ⟨¬ σ ≤ (σ ^ 2 * qs ^ j) ^ a, h5.mono fun x hx => by rw [← not_le, hx]⟩

/-- An interval contains a step outside a meagre and a countable set. -/
lemma exists_step_avoid {α β : ℝ} (h : α < β) {Z E : Set ℝ} (hZ : IsMeagre Z) (hE : E.Countable) :
    ∃ qs ∈ Ioo α β, qs ∉ Z ∧ qs ∉ E := by
  have h1 : IsMeagre (Z ∪ E) := hZ.union (isMeagre_countable hE)
  have h2 : Dense (Z ∪ E)ᶜ := dense_of_mem_residual h1
  obtain ⟨x, hx, hx'⟩ := h2.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h)
  exact ⟨x, hx', fun h => hx (Or.inl h), fun h => hx (Or.inr h)⟩

/-! ## The factor -/

/-- The approach of step, number of stages and side to the limit. -/
def horLim (qs : ℝ) : Filter (ℝ × ℕ × ℕ) := 𝓝 qs ×ˢ (atTop ×ˢ atTop)

instance (qs : ℝ) : NeBot (horLim qs) := by unfold horLim; infer_instance

lemma tendsto_horLim {Y : Type*} {l : Filter Y} {qs : ℝ} {q : Y → ℝ} {m L : Y → ℕ} (hq : Tendsto q l (𝓝 qs))
    (hm : Tendsto m l atTop) (hL : Tendsto L l atTop) : Tendsto (fun y => (q y, m y, L y)) l (horLim qs) :=
  hq.prodMk (hm.prodMk hL)

/-- **The excluded factors.** `T` is given before the constants, the numbers of stages and the volumes; the limits `y` depend on the
factor, not on the sequence of horizons. -/
theorem exists_avoid_kappa {I : Type*} [Countable I] {S : I → Type*} [∀ i, TopologicalSpace (S i)] {qs : ℝ}
    {F : ∀ i, ℝ → ℝ × ℕ × ℕ → S i} (h : ∀ i, TameOn (fun _ => horLim qs) (Ioo (15 / 16) 1) (F i)) :
    ∃ T : Set ℝ, T.Countable ∧ (∃ κ ∈ Ioo (15 / 16 : ℝ) 1, κ ∉ T) ∧
      ∀ κ ∈ Ioo (15 / 16 : ℝ) 1, κ ∉ T → ∃ y : ∀ i, S i,
        ∀ {Y : Type} {l : Filter Y} {q : Y → ℝ} {m L : Y → ℕ}, Tendsto q l (𝓝 qs) → Tendsto m l atTop → Tendsto L l atTop →
          ∀ i, Tendsto (fun n => F i κ (q n, m n, L n)) l (𝓝 (y i)) := by
  choose B D hB _ h using h
  have hT : (⋃ i, B i).Countable := countable_iUnion hB
  refine ⟨⋃ i, B i, hT, exists_mem_Ioo_notMem (by norm_num) hT, fun κ hκ hn => ?_⟩
  choose y _ hy using fun i => h i κ hκ fun h => hn (mem_iUnion.2 ⟨i, h⟩)
  exact ⟨y, fun hq hm hL i => (hy i).comp (tendsto_horLim hq hm hL)⟩

/-- The same for countably many decision trees whose tested numbers converge along the branch that is followed. -/
theorem Tree.exists_avoid_kappa {I : Type*} [Countable I] {S : I → Type*} [∀ i, TopologicalSpace (S i)] {qs : ℝ}
    (R : ∀ i, Tree (ℝ × ℕ × ℕ) (S i)) (h : ∀ i, ∀ κ ∈ Ioo (15 / 16 : ℝ) 1, (R i).Conv (horLim qs) κ) :
    ∃ T : Set ℝ, T.Countable ∧ (∃ κ ∈ Ioo (15 / 16 : ℝ) 1, κ ∉ T) ∧
      ∀ κ ∈ Ioo (15 / 16 : ℝ) 1, κ ∉ T → ∃ y : ∀ i, S i,
        ∀ {Y : Type} {l : Filter Y} {q : Y → ℝ} {m L : Y → ℕ}, Tendsto q l (𝓝 qs) → Tendsto m l atTop → Tendsto L l atTop →
          ∀ i, Tendsto (fun n => (R i).run κ (q n, m n, L n)) l (𝓝 (y i)) :=
  VarStep.exists_avoid_kappa (F := fun i κ x => (R i).run κ x) fun i => (R i).tameOn _ (h i)

end

end Anderson3D.VarStep
