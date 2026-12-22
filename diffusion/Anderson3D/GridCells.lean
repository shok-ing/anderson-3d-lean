import Anderson3D.PrefixLemma

/-!
# Cells of a dyadic mesh

Two selections without choice: the greedy merging of the first dyadic mesh whose cells pass a test, and the list
of the mesh cells which fail a test.
-/

namespace Anderson3D.GridCells

open Set Anderson3D.PrefixLemma

noncomputable section

/-- Mesh points. -/
def pt (a b : ℝ) (n k : ℕ) : ℝ := a + k * ((b - a) / 2 ^ n)

lemma pt_zero (a b : ℝ) (n : ℕ) : pt a b n 0 = a := by simp [pt]

lemma pt_top (a b : ℝ) (n : ℕ) : pt a b n (2 ^ n) = b := by
  unfold pt; push_cast; rw [mul_div_cancel₀ _ (by positivity)]; ring

lemma pt_succ (a b : ℝ) (n k : ℕ) : pt a b n (k + 1) = pt a b n k + (b - a) / 2 ^ n := by
  unfold pt; push_cast; ring

lemma pt_strictMono {a b : ℝ} (h : a < b) (n : ℕ) : StrictMono (pt a b n) := fun i j hij => by
  have h1 : 0 < (b - a) / 2 ^ n := div_pos (sub_pos.2 h) (by positivity)
  have h2 : (i : ℝ) < j := by exact_mod_cast hij
  unfold pt; gcongr

lemma pt_mono {a b : ℝ} (h : a ≤ b) (n : ℕ) : Monotone (pt a b n) := fun i j hij => by
  have h1 : 0 ≤ (b - a) / 2 ^ n := div_nonneg (sub_nonneg.2 h) (by positivity)
  have h2 : (i : ℝ) ≤ j := by exact_mod_cast hij
  unfold pt; gcongr

open Classical in
/-- First level with a property. -/
def lev (Q : ℕ → Prop) : ℕ := if h : ∃ n, Q n then Nat.find h else 0

lemma lev_spec {Q : ℕ → Prop} (h : ∃ n, Q n) : Q (lev Q) := by
  classical
  unfold lev; rw [dite_eq_left h]; exact Nat.find_spec h

lemma lev_min {Q : ℕ → Prop} (h : ∃ n, Q n) {k : ℕ} (hk : k < lev Q) : ¬ Q k := by
  classical
  unfold lev at hk; rw [dite_eq_left h] at hk; exact Nat.find_min h hk

/-- A point of `[x 0, x m]` lies in a cell. -/
lemma exists_index (x : ℕ → ℝ) {E : ℝ} (h0 : x 0 ≤ E) : ∀ m, E ≤ x m → 0 < m →
    ∃ k < m, E ∈ Icc (x k) (x (k + 1))
  | 0, _, h => absurd h (lt_irrefl 0)
  | m + 1, h, _ => by
    by_cases h1 : E ≤ x m
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨0, Nat.one_pos, h0, h⟩
      · obtain ⟨k, hk, h2⟩ := exists_index x h0 m h1 hm
        exact ⟨k, hk.trans (Nat.lt_succ_self m), h2⟩
    · exact ⟨m, Nat.lt_succ_self m, (not_le.1 h1).le, h⟩

/-! ## Greedy cells -/

variable (P : ℝ → ℝ → Prop) (a b : ℝ)

/-- The first mesh whose cells pass the test. -/
def glev : ℕ := lev fun n => ∀ k < 2 ^ n, P (pt a b n k) (pt a b n (k + 1))

/-- Greedy cuts of that mesh. -/
def gcut (i : ℕ) : ℕ := gidx P (pt a b (glev P a b)) (2 ^ glev P a b) i

open Classical in
/-- Greedy cells: left end, right end, length. -/
def gcell (i : ℕ) : Option (ℝ × ℝ × ℝ) :=
  if gcut P a b i < 2 ^ glev P a b then
    some (pt a b (glev P a b) (gcut P a b i), pt a b (glev P a b) (gcut P a b (i + 1)),
      pt a b (glev P a b) (gcut P a b (i + 1)) - pt a b (glev P a b) (gcut P a b i))
  else none

variable {P a b}

theorem gcell_spec (hab : a < b) (hex : ∃ n, ∀ k < 2 ^ n, P (pt a b n k) (pt a b n (k + 1))) {i : ℕ}
    {c : ℝ × ℝ × ℝ} (h : gcell P a b i = some c) :
    a ≤ c.1 ∧ c.1 < c.2.1 ∧ c.2.1 ≤ b ∧ c.2.2 = c.2.1 - c.1 ∧ P c.1 c.2.1 := by
  classical
  have hcell := lev_spec hex
  change ∀ k < 2 ^ glev P a b, P (pt a b (glev P a b) k) (pt a b (glev P a b) (k + 1)) at hcell
  unfold gcell at h
  split_ifs at h with h1
  obtain rfl := Option.some.inj h
  have h2 := gstep_spec hcell h1
  refine ⟨?_, pt_strictMono hab _ h2.1, ?_, rfl, h2.2.2.1⟩
  · exact (pt_zero a b _).symm.le.trans (pt_mono hab.le _ (Nat.zero_le _))
  · exact (pt_mono hab.le _ h2.2.1).trans (pt_top a b _).le

theorem gcell_cover (hab : a < b) (hex : ∃ n, ∀ k < 2 ^ n, P (pt a b n k) (pt a b n (k + 1)))
    (S : Finset ℝ) (hS : ∀ u v, a ≤ u → u ≤ v → v ≤ b → (∀ s ∈ S, s ∉ Icc u v) → P u v) {M : ℕ}
    (hM : 3 * S.card + 1 ≤ M) {E : ℝ} (hE : E ∈ Icc a b) :
    ∃ i < M, ∃ c, gcell P a b i = some c ∧ E ∈ Icc c.1 c.2.1 := by
  classical
  have hcell := lev_spec hex
  change ∀ k < 2 ^ glev P a b, P (pt a b (glev P a b) k) (pt a b (glev P a b) (k + 1)) at hcell
  have hgr := greedy_cuts (pt_strictMono hab (glev P a b)) hcell S
    (by rw [pt_zero, pt_top]; exact hS)
  have hend : pt a b (glev P a b) (gcut P a b (3 * S.card + 1)) = b := by
    unfold gcut; rw [hgr.1, pt_top]
  have hex2 : ∃ i, E ≤ pt a b (glev P a b) (gcut P a b (i + 1)) := ⟨3 * S.card, by rw [hend]; exact hE.2⟩
  have h1 := Nat.find_spec hex2
  have h2 : Nat.find hex2 ≤ 3 * S.card := Nat.find_min' hex2 (by rw [hend]; exact hE.2)
  set i := Nat.find hex2 with hi
  have h3 : pt a b (glev P a b) (gcut P a b i) ≤ E := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0]; exact (pt_zero a b _).le.trans hE.1
    · have h4 := Nat.find_min hex2 (m := i - 1) (by omega)
      rw [Nat.sub_add_cancel h0] at h4; exact (not_le.1 h4).le
  by_cases h5 : gcut P a b i < 2 ^ glev P a b
  · exact ⟨i, by omega, _, by unfold gcell; rw [ite_eq_left h5], h3, h1⟩
  -- the point is the right end
  have h6 : E = b := le_antisymm hE.2 ((pt_top a b _).symm.le.trans ((pt_mono hab.le _ (not_lt.1 h5)).trans h3))
  exfalso
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · rw [h0] at h5; exact h5 (Nat.two_pow_pos _)
  · refine Nat.find_min hex2 (m := i - 1) (by omega) ?_
    rw [Nat.sub_add_cancel h0, h6]
    exact (pt_top a b _).symm.le.trans (pt_mono hab.le _ (not_lt.1 h5))

/-! ## Cells failing a test -/

variable (B : ℝ → ℝ → Prop) (a b : ℝ) (n : ℕ)

open Classical in
/-- Indices of the failing cells. -/
def badIdx : List ℕ := (List.range (2 ^ n)).filter fun k => decide (B (pt a b n k) (pt a b n (k + 1)))

/-- The failing cells in order; slot `0` is empty. -/
def bcell : ℕ → Option (ℝ × ℝ)
  | 0 => none
  | i + 1 => ((badIdx B a b n)[i]?).map fun k => (pt a b n k, pt a b n (k + 1))

variable {B a b n}

theorem bcell_spec (hab : a ≤ b) {i : ℕ} {p : ℝ × ℝ} (h : bcell B a b n i = some p) :
    a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b ∧ p.2 - p.1 = (b - a) / 2 ^ n := by
  classical
  cases i with
  | zero => exact absurd h (by simp [bcell])
  | succ i =>
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    have h1 := List.mem_range.1 (List.mem_of_mem_filter (List.mem_of_getElem? hk))
    refine ⟨?_, pt_mono hab _ (Nat.le_succ k), ?_, ?_⟩
    · exact (pt_zero a b _).symm.le.trans (pt_mono hab _ (Nat.zero_le _))
    · exact (pt_mono hab _ h1).trans (pt_top a b _).le
    · change pt a b n (k + 1) - pt a b n k = _
      rw [pt_succ]; ring

theorem bcell_out {M : ℕ} (hM : (badIdx B a b n).length < M) {E : ℝ} (hE : E ∈ Icc a b)
    (h : ∀ i < M, ∀ p, bcell B a b n i = some p → E ∉ Icc p.1 p.2) :
    ∃ u v, E ∈ Icc u v ∧ ¬ B u v := by
  classical
  obtain ⟨k, hk, h1⟩ := exists_index (pt a b n) ((pt_zero a b n).le.trans hE.1) (2 ^ n)
    (hE.2.trans (pt_top a b n).symm.le) (Nat.two_pow_pos n)
  refine ⟨_, _, h1, fun hB => ?_⟩
  have h2 : k ∈ badIdx B a b n := List.mem_filter.2 ⟨List.mem_range.2 hk, decide_eq_true hB⟩
  obtain ⟨i, hi, h3⟩ := List.getElem_of_mem h2
  exact h (i + 1) (by omega) (pt a b n k, pt a b n (k + 1))
    (by change ((badIdx B a b n)[i]?).map _ = _; rw [List.getElem?_eq_getElem hi, h3]; rfl) h1

/-- Number of cells of a mesh of step `d` that meet an interval of length `2 r`. -/
lemma card_near (N : ℕ) {m r d : ℝ} (a : ℝ) (hr : 0 < r) (hd : 0 < d) (T : Finset ℕ) (_hT : T ⊆ Finset.range N)
    (h : ∀ k ∈ T, ∃ E ∈ Icc (a + k * d) (a + k * d + d), |m - E| < r) : (T.card : ℝ) ≤ 2 * r / d + 2 := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.card_empty, Nat.cast_zero]; positivity
  have h0 := T.min'_mem hne
  set k0 := T.min' hne
  have hq : 0 ≤ 2 * r / d + 1 := by positivity
  have h1 : T ⊆ Finset.Icc k0 (k0 + ⌊2 * r / d + 1⌋₊) := fun k hk => by
    refine Finset.mem_Icc.2 ⟨T.min'_le k hk, ?_⟩
    obtain ⟨E, h2, h3⟩ := h k hk
    obtain ⟨e, h4, h5⟩ := h k0 h0
    rw [abs_lt] at h3 h5
    have h6 : ((k : ℝ) - k0) * d ≤ 2 * r + d := by linarith only [h2.1, h4.2, h3.1, h5.2]
    have h7 : (k : ℝ) - k0 ≤ 2 * r / d + 1 := by
      rw [← div_self hd.ne', ← add_div, le_div_iff₀ hd]; exact h6
    have h8 : k - k0 ≤ ⌊2 * r / d + 1⌋₊ := Nat.le_floor (by
      rw [Nat.cast_sub (T.min'_le k hk)]; exact h7)
    omega
  have h2 := Finset.card_le_card h1
  rw [Nat.card_Icc] at h2
  have h3 : (T.card : ℝ) ≤ (⌊2 * r / d + 1⌋₊ : ℝ) + 1 := by exact_mod_cast (by omega : T.card ≤ ⌊2 * r / d + 1⌋₊ + 1)
  linarith [Nat.floor_le hq]

/-- **Number of failing cells**, if every failing cell has a point within `r` of one of the points `m i`. -/
theorem badIdx_length {ι : Type*} [Fintype ι] (m : ι → ℝ) {r : ℝ} (hr : 0 < r) (hab : a < b)
    (h : ∀ u v, B u v → ∃ E ∈ Icc u v, ∃ i, |m i - E| < r) :
    ((badIdx B a b n).length : ℝ) ≤ Fintype.card ι * (2 * r / ((b - a) / 2 ^ n) + 2) := by
  classical
  have hd : 0 < (b - a) / 2 ^ n := div_pos (sub_pos.2 hab) (by positivity)
  set T := (badIdx B a b n).toFinset with hT
  have h1 : (badIdx B a b n).length = T.card := (List.toFinset_card_of_nodup (List.nodup_range.filter _)).symm
  let U : ι → Finset ℕ := fun i => T.filter fun k => ∃ E ∈ Icc (pt a b n k) (pt a b n (k + 1)), |m i - E| < r
  have h2 : T ⊆ Finset.univ.biUnion U := fun k hk => by
    have h3 := List.mem_filter.1 (List.mem_toFinset.1 hk)
    obtain ⟨E, h4, i, h5⟩ := h _ _ (of_decide_eq_true h3.2)
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨hk, E, h4, h5⟩⟩
  have h3 : ∀ i, ((U i).card : ℝ) ≤ 2 * r / ((b - a) / 2 ^ n) + 2 := fun i =>
    card_near (2 ^ n) a hr hd (U i) (fun k hk => by
      have h4 := List.mem_filter.1 (List.mem_toFinset.1 (Finset.mem_filter.1 hk).1)
      exact Finset.mem_range.2 (List.mem_range.1 h4.1)) fun k hk => by
      obtain ⟨E, h4, h5⟩ := (Finset.mem_filter.1 hk).2
      rw [pt_succ] at h4
      exact ⟨E, h4, h5⟩
  rw [h1]
  calc (T.card : ℝ) ≤ ((∑ i, (U i).card : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card h2).trans Finset.card_biUnion_le
    _ ≤ ∑ _i : ι, (2 * r / ((b - a) / 2 ^ n) + 2) := by rw [Nat.cast_sum]; exact Finset.sum_le_sum fun i _ => h3 i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end

end Anderson3D.GridCells
