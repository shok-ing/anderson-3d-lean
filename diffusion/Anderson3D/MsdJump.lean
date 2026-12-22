import Anderson3D.MsdChain

/-!
# The jump bound of a reversible chain from a two-sided form bound

`jump_of_form`: if the Dirichlet form of the chain is comparable with a gradient form on a larger set of sites, and a
Poincare inequality with density holds at the scale `R`, then the truncated jump rate of any Lipschitz coordinate `f`
is bounded by the Dirichlet form (hypothesis `Jump` of `chain_moment_split`). The test functions are products with hat
functions of `f / R`.

`density_poincare`: the Poincare inequality on a commutative group, if the active sites have density at least one half
in every translated box.
-/

namespace Anderson3D.Msd

open Finset
open scoped BigOperators

noncomputable section

/-! ### Hat functions -/

/-- Hat function centred at the integer `z`. -/
def hat (z : ℕ) (s : ℝ) : ℝ := max 0 (1 - |s - z|)

lemma hat_nonneg (z : ℕ) (s : ℝ) : 0 ≤ hat z s := le_max_left _ _

lemma hat_eq_zero {z : ℕ} {s : ℝ} (h : 1 ≤ |s - z|) : hat z s = 0 := max_eq_left (by linarith)

lemma hat_eq {z : ℕ} {s : ℝ} (h : |s - z| ≤ 1) : hat z s = 1 - |s - z| := max_eq_right (by linarith)

lemma hat_lip (z : ℕ) (s s' : ℝ) : |hat z s - hat z s'| ≤ |s - s'| := by
  unfold hat
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs (1 - |s - z|) (1 - |s' - z|) 0).trans ?_
  have h : (1 - |s - z|) - (1 - |s' - z|) = |s' - z| - |s - z| := by ring
  rw [h]
  refine (abs_abs_sub_abs_le _ _).trans (le_of_eq ?_)
  rw [show s' - z - (s - z) = -(s - s') by ring, abs_neg]

/-- Values on a cell. -/
lemma hat_cell {j : ℕ} {s : ℝ} (h1 : (j : ℝ) ≤ s) (h2 : s ≤ j + 1) (z : ℕ) :
    hat z s = if z = j then 1 - (s - j) else if z = j + 1 then s - j else 0 := by
  split_ifs with ha hb
  · have hz : (z : ℝ) = j := by rw [ha]
    have e1 : |s - z| = s - z := abs_of_nonneg (by linarith)
    rw [hat_eq (by linarith), e1, hz]
  · have hz : (z : ℝ) = j + 1 := by rw [hb]; push_cast; ring
    have e1 : |s - z| = -(s - z) := abs_of_nonpos (by linarith)
    rw [hat_eq (by linarith), e1]; linarith
  · refine hat_eq_zero ?_
    rcases lt_or_gt_of_ne ha with h | h
    · have : (z : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
    · have : (j : ℝ) + 2 ≤ z := by exact_mod_cast (by omega : j + 2 ≤ z)
      exact le_trans (by linarith) (neg_le_abs _)

lemma hat_sum_sq {m : ℕ} {s : ℝ} (h0 : 0 ≤ s) : ∑ z ∈ range m, hat z s ^ 2 ≤ 1 := by
  set j := ⌊s⌋₊
  have h1 : (j : ℝ) ≤ s := Nat.floor_le h0
  have h2 : s ≤ j + 1 := (Nat.lt_floor_add_one s).le
  calc _ ≤ ∑ z ∈ range m, ((if z = j then (1 - (s - j)) ^ 2 else 0) + if z = j + 1 then (s - j) ^ 2 else 0) := by
        refine sum_le_sum fun z _ => ?_
        rw [hat_cell h1 h2]
        split_ifs with ha hb hb
        · omega
        · simp
        · simp
        · simp
    _ ≤ (1 - (s - j)) ^ 2 + (s - j) ^ 2 := by
        rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
        refine add_le_add ?_ ?_ <;> split_ifs <;> first | exact le_rfl | positivity
    _ ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

lemma hat_grad {m : ℕ} {s s' : ℝ} (h0 : 0 ≤ s) (h0' : 0 ≤ s') :
    ∑ z ∈ range m, (hat z s - hat z s') ^ 2 ≤ 4 * (s - s') ^ 2 := by
  have cell : ∀ {s : ℝ}, 0 ≤ s → ∀ z, z ∉ ({⌊s⌋₊, ⌊s⌋₊ + 1} : Finset ℕ) → hat z s = 0 := fun {s} h z hz => by
    rw [hat_cell (Nat.floor_le h) (Nat.lt_floor_add_one s).le]
    simp only [mem_insert, mem_singleton, not_or] at hz
    rw [ite_eq_right hz.1, ite_eq_right hz.2]
  set W : Finset ℕ := {⌊s⌋₊, ⌊s⌋₊ + 1} ∪ {⌊s'⌋₊, ⌊s'⌋₊ + 1} with hW
  have hc : W.card ≤ 4 := (card_union_le _ _).trans (add_le_add card_le_two card_le_two)
  have hz : ∀ z, z ∉ W → (hat z s - hat z s') ^ 2 = 0 := fun z hz => by
    rw [hW, mem_union, not_or] at hz
    rw [cell h0 z hz.1, cell h0' z hz.2]; ring
  calc _ ≤ ∑ z ∈ range m, if z ∈ W then (s - s') ^ 2 else 0 := by
        refine sum_le_sum fun z _ => ?_
        split_ifs with h
        · rw [← sq_abs, ← sq_abs (s - s')]; exact pow_le_pow_left₀ (abs_nonneg _) (hat_lip z s s') 2
        · exact (hz z h).le
    _ = ((range m).filter (· ∈ W)).card * (s - s') ^ 2 := by rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have : ((range m).filter (· ∈ W)).card ≤ W.card := card_le_card fun z hz => (mem_filter.1 hz).2
        exact_mod_cast this.trans hc

lemma hat_sep_aux {m : ℕ} {s s' : ℝ} (h0 : 0 ≤ s) (hss : s ≤ s') (hm : s' + 1 < m) :
    min 1 ((s - s') ^ 2) ≤ 2 * ∑ z ∈ range m, (hat z s - hat z s') ^ 2 := by
  have h0' := h0.trans hss
  set j := ⌊s⌋₊
  set k := ⌊s'⌋₊
  have a1 : (j : ℝ) ≤ s := Nat.floor_le h0
  have a2 : s ≤ j + 1 := (Nat.lt_floor_add_one s).le
  have b1 : (k : ℝ) ≤ s' := Nat.floor_le h0'
  have b2 : s' ≤ k + 1 := (Nat.lt_floor_add_one s').le
  have hjk : j ≤ k := Nat.floor_mono hss
  have hkm : k + 1 < m := by exact_mod_cast (by linarith : (k : ℝ) + 1 < m)
  have two : ∀ {u v : ℕ}, u ≠ v → u < m → v < m → (hat u s - hat u s') ^ 2 + (hat v s - hat v s') ^ 2 ≤
      ∑ z ∈ range m, (hat z s - hat z s') ^ 2 := fun {u v} huv hu hv => by
    rw [← sum_pair huv (f := fun z => (hat z s - hat z s') ^ 2)]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rw [mem_range]; rcases hz with rfl | rfl <;> assumption
  have cs := hat_cell a1 a2
  have cs' := hat_cell b1 b2
  rcases Nat.lt_or_ge (j + 1) k with h | h
  · -- disjoint cells
    refine (min_le_left _ _).trans ?_
    have t := two (u := j) (v := j + 1) (by omega) (by omega) (by omega)
    have v1 : hat j s = 1 - (s - j) := by rw [cs]; simp
    have v2 : hat (j + 1) s = s - j := by rw [cs]; simp
    have n1 : j ≠ k := by omega
    have n2 : j ≠ k + 1 := by omega
    have n3 : j + 1 ≠ k := by omega
    have n4 : j + 1 ≠ k + 1 := by omega
    have v3 : hat j s' = 0 := by rw [cs', ite_eq_right n1, ite_eq_right n2]
    have v4 : hat (j + 1) s' = 0 := by rw [cs', ite_eq_right n3, ite_eq_right n4]
    rw [v1, v2, v3, v4] at t
    nlinarith [sq_nonneg (2 * (s - j) - 1)]
  · refine (min_le_right _ _).trans ?_
    rcases Nat.eq_or_lt_of_le hjk with e | e
    · -- same cell
      have t := two (u := j) (v := j + 1) (by omega) (by omega) (by omega)
      have hk : (k : ℝ) = j := by rw [← e]
      have n1 : j + 1 = k + 1 := by omega
      have n2 : j + 1 ≠ k := by omega
      have v1 : hat j s = 1 - (s - j) := by rw [cs]; simp
      have v2 : hat (j + 1) s = s - j := by rw [cs]; simp
      have v3 : hat j s' = 1 - (s' - j) := by rw [cs', ite_eq_left e, hk]
      have v4 : hat (j + 1) s' = s' - j := by rw [cs', ite_eq_right n2, ite_eq_left n1, hk]
      rw [v1, v2, v3, v4] at t
      nlinarith [sq_nonneg (s - s')]
    · -- neighbouring cells
      have t := two (u := j) (v := j + 2) (by omega) (by omega) (by omega)
      have e' : k = j + 1 := by omega
      have hk : (k : ℝ) = j + 1 := by rw [e']; push_cast; ring
      have n1 : j ≠ k := by omega
      have n2 : j ≠ k + 1 := by omega
      have n3 : j + 2 ≠ k := by omega
      have n4 : j + 2 = k + 1 := by omega
      have v1 : hat j s = 1 - (s - j) := by rw [cs]; simp
      have v2 : hat (j + 2) s = 0 := by rw [cs]; simp
      have v3 : hat j s' = 0 := by rw [cs', ite_eq_right n1, ite_eq_right n2]
      have v4 : hat (j + 2) s' = s' - (j + 1) := by rw [cs', ite_eq_right n3, ite_eq_left n4, hk]
      rw [v1, v2, v3, v4] at t
      nlinarith [sq_nonneg ((1 - (s - j)) - (s' - (j + 1)))]

/-- Hat functions separate points. -/
lemma hat_sep {m : ℕ} {s s' : ℝ} (h0 : 0 ≤ s) (h0' : 0 ≤ s') (hm : s + 1 < m) (hm' : s' + 1 < m) :
    min 1 ((s - s') ^ 2) ≤ 2 * ∑ z ∈ range m, (hat z s - hat z s') ^ 2 := by
  rcases le_total s s' with h | h
  · exact hat_sep_aux h0 h hm'
  · have := hat_sep_aux h0' h hm
    rw [show (s' - s) ^ 2 = (s - s') ^ 2 by ring] at this
    simpa only [show ∀ z : ℕ, (hat z s' - hat z s) ^ 2 = (hat z s - hat z s') ^ 2 from fun z => by ring] using this

/-! ### The jump bound -/

variable {V W E : Type*} [Fintype V] [Fintype W] [Fintype E]

/-- Gradient form for maps `sh e`. -/
def gradF (sh : E → W → W) (v : W → ℝ) : ℝ := ∑ x, ∑ e, (v (sh e x) - v x) ^ 2

lemma gradF_nonneg (sh : E → W → W) (v : W → ℝ) : 0 ≤ gradF sh v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

set_option maxHeartbeats 1600000 in
/-- **The jump bound from a two-sided form bound.** -/
theorem jump_of_form {μ : V → ℝ} {P : Matrix V V ℝ} (h : RevChain μ P) (ι : V → W) (sh : E → W → W) {f : W → ℝ}
    {c1 c2 c3 t α R Λ : ℝ} (hc1 : 0 ≤ c1) (hc3 : 0 ≤ c3) (hc2 : 0 ≤ c2) (ht : 0 < t) (hα0 : 0 < α) (hα : α ≤ 1) (hR : 0 < R)
    (hRt : α * R ^ 2 * t = 1) (hf0 : ∀ x, 0 ≤ f x) (hfL : ∀ e x, |f (sh e x) - f x| ≤ Λ)
    (hU : ∀ v : W → ℝ, dirF μ P (fun x => v (ι x)) ≤ c1 / t * gradF sh v)
    (hL : ∀ u : V → ℝ, ∃ v : W → ℝ, ∑ x, μ x * (u x - v (ι x)) ^ 2 + 1 / t * gradF sh v ≤ c2 * dirF μ P u)
    (hD : ∀ v : W → ℝ, ∑ x, v x ^ 2 ≤ c3 * (∑ x, μ x * v (ι x) ^ 2 + R ^ 2 * gradF sh v)) :
    Jump μ P (fun x y => min 1 (|f (ι y) - f (ι x)| ^ 2 / R ^ 2))
      (c2 * (2 + 48 * c1 + 384 * c1 * (Fintype.card E * Λ ^ 2 * c3)) + 256 * c1 * (Fintype.card E * Λ ^ 2 * c3)) α := by
  classical
  intro u
  obtain ⟨v, hv⟩ := hL u
  set g := gradF sh v
  have hg : 0 ≤ g := gradF_nonneg sh v
  set δ := ∑ x, μ x * (u x - v (ι x)) ^ 2
  have hδ : 0 ≤ δ := sum_nonneg fun x _ => mul_nonneg (h.mu0 x) (sq_nonneg _)
  set a : V → V → ℝ := fun x y => min 1 (|f (ι y) - f (ι x)| ^ 2 / R ^ 2) with ha
  have ha0 : ∀ x y, 0 ≤ a x y := fun x y => le_min zero_le_one (by positivity)
  have ha1 : ∀ x y, a x y ≤ 1 := fun x y => min_le_left _ _
  have hp : ∀ x y, 0 ≤ μ x * P x y := fun x y => mul_nonneg (h.mu0 x) (h.nn x y)
  set w : V → ℝ := fun x => v (ι x) with hw
  set s : W → ℝ := fun x => f x / R with hs
  have hs0 : ∀ x, 0 ≤ s x := fun x => div_nonneg (hf0 x) hR.le
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ x, s x + 1 < m := by
    obtain ⟨m, hm⟩ := exists_nat_gt (∑ x, s x + 1)
    exact ⟨m, fun x => lt_of_le_of_lt (by linarith [single_le_sum (fun y _ => hs0 y) (mem_univ x)]) hm⟩
  -- (1) replace `u` by `v`
  have s1 : ∑ x, ∑ y, μ x * P x y * (a x y * u x ^ 2) ≤ 2 * ∑ x, ∑ y, μ x * P x y * (a x y * w x ^ 2) + 2 * δ := by
    have e : 2 * δ = 2 * ∑ x, ∑ y, μ x * P x y * (u x - w x) ^ 2 := by
      congr 1; refine sum_congr rfl fun x _ => ?_
      rw [show (∑ y, μ x * P x y * (u x - w x) ^ 2) = μ x * (u x - w x) ^ 2 * ∑ y, P x y by
        rw [mul_sum]; exact sum_congr rfl fun y _ => by ring, h.row, mul_one]
    rw [e]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    have h1 : a x y * u x ^ 2 ≤ 2 * (a x y * w x ^ 2) + 2 * (u x - w x) ^ 2 := by
      have h2 : u x ^ 2 ≤ 2 * w x ^ 2 + 2 * (u x - w x) ^ 2 := by nlinarith [sq_nonneg (2 * w x - u x)]
      have h3 := mul_le_mul_of_nonneg_left h2 (ha0 x y)
      have h4 := mul_le_of_le_one_left (sq_nonneg (u x - w x)) (ha1 x y)
      linarith
    have := mul_le_mul_of_nonneg_left h1 (hp x y)
    linarith
  -- (2) hat functions
  have s2 : ∑ x, ∑ y, μ x * P x y * (a x y * w x ^ 2) ≤
      8 * ∑ z ∈ range m, dirF μ P (fun x => v (ι x) * hat z (s (ι x))) + 8 * dirF μ P w := by
    have e1 : 8 * ∑ z ∈ range m, dirF μ P (fun x => v (ι x) * hat z (s (ι x))) =
        ∑ x, ∑ y, μ x * P x y * ∑ z ∈ range m, 4 * (w x * hat z (s (ι x)) - w y * hat z (s (ι y))) ^ 2 := by
      simp only [dirF, mul_sum]
      rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
    have e2 : 8 * dirF μ P w = ∑ x, ∑ y, μ x * P x y * (4 * (w x - w y) ^ 2) := by
      simp only [dirF, mul_sum]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [e1, e2]
    simp only [← sum_add_distrib, ← mul_add]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hp x y)
    have h1 : a x y ≤ 2 * ∑ z ∈ range m, (hat z (s (ι x)) - hat z (s (ι y))) ^ 2 := by
      have := hat_sep (hs0 (ι x)) (hs0 (ι y)) (hm (ι x)) (hm (ι y))
      refine le_trans (le_of_eq ?_) this
      simp only [ha, hs]; congr 1
      rw [sq_abs, ← sub_div, div_pow]; congr 1; ring
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (w x))
    have h3 : ∑ z ∈ range m, 4 * (hat z (s (ι y)) ^ 2 * (w x - w y) ^ 2) ≤ 4 * (w x - w y) ^ 2 := by
      rw [← mul_sum, ← sum_mul]
      have := mul_le_of_le_one_left (sq_nonneg (w x - w y)) (hat_sum_sq (m := m) (hs0 (ι y)))
      linarith
    refine h2.trans (le_trans ?_ (add_le_add_right h3 _))
    rw [← sum_add_distrib, mul_assoc, sum_mul, mul_sum]
    refine sum_le_sum fun z _ => ?_
    nlinarith [sq_nonneg (w x * hat z (s (ι x)) - w y * hat z (s (ι y)) + hat z (s (ι y)) * (w x - w y))]
  -- (3) gradients
  set M := ∑ x, v x ^ 2
  have hM : 0 ≤ M := sum_nonneg fun x _ => sq_nonneg _
  have s3 : ∑ z ∈ range m, gradF sh (fun x => v x * hat z (s x)) ≤ 2 * g + 8 * (Fintype.card E * Λ ^ 2 / R ^ 2) * M := by
    have e1 : ∑ z ∈ range m, gradF sh (fun x => v x * hat z (s x)) =
        ∑ x, ∑ e, ∑ z ∈ range m, (v (sh e x) * hat z (s (sh e x)) - v x * hat z (s x)) ^ 2 := by
      simp only [gradF]; rw [sum_comm]; exact sum_congr rfl fun x _ => sum_comm
    have e2 : 2 * g + 8 * (Fintype.card E * Λ ^ 2 / R ^ 2) * M =
        ∑ x, ∑ e : E, (2 * (v (sh e x) - v x) ^ 2 + 8 * (Λ ^ 2 / R ^ 2) * v x ^ 2) := by
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, g, M, gradF, mul_sum]
      congr 1; exact sum_congr rfl fun x _ => by ring
    rw [e1, e2]
    refine sum_le_sum fun x _ => sum_le_sum fun e _ => ?_
    have h1 : ∑ z ∈ range m, (v (sh e x) * hat z (s (sh e x)) - v x * hat z (s x)) ^ 2 ≤
        2 * (v (sh e x) - v x) ^ 2 * ∑ z ∈ range m, hat z (s (sh e x)) ^ 2 +
          2 * v x ^ 2 * ∑ z ∈ range m, (hat z (s (sh e x)) - hat z (s x)) ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun z _ => ?_
      nlinarith [sq_nonneg ((v (sh e x) - v x) * hat z (s (sh e x)) - v x * (hat z (s (sh e x)) - hat z (s x)))]
    have h2 := hat_sum_sq (m := m) (hs0 (sh e x))
    have h3 : ∑ z ∈ range m, (hat z (s (sh e x)) - hat z (s x)) ^ 2 ≤ 4 * (Λ ^ 2 / R ^ 2) := by
      refine (hat_grad (hs0 _) (hs0 _)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      simp only [hs]
      rw [← sub_div, div_pow]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg R)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hfL e x) 2
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * (v (sh e x) - v x) ^ 2)
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * v x ^ 2)
    linarith
  -- (4) mass of `v`
  set A := (Fintype.card E : ℝ) * Λ ^ 2 * c3 with hA
  have hA0 : 0 ≤ A := by positivity
  have hct : 0 ≤ c1 / t := div_nonneg hc1 ht.le
  set mu := massF μ u
  have hmu : 0 ≤ mu := massF_nonneg h u
  have s4 : M ≤ c3 * (2 * mu + 2 * δ + R ^ 2 * g) := by
    refine (hD v).trans (mul_le_mul_of_nonneg_left ?_ hc3)
    refine add_le_add ?_ le_rfl
    simp only [mu, δ, massF, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (2 * u x - v (ι x))] :
      v (ι x) ^ 2 ≤ 2 * u x ^ 2 + 2 * (u x - v (ι x)) ^ 2) (h.mu0 x)
    linarith
  -- (5) conclusion
  have s5 : ∑ z ∈ range m, dirF μ P (fun x => v (ι x) * hat z (s (ι x))) ≤
      c1 / t * (2 * g + 8 * (Fintype.card E * Λ ^ 2 / R ^ 2) * M) := by
    refine (sum_le_sum fun z _ => hU fun x => v x * hat z (s x)).trans ?_
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left s3 hct
  have hR2 : 1 / (t * R ^ 2) = α := by rw [div_eq_iff (by positivity)]; linarith
  set G := 1 / t * g with hG
  have hG0 : 0 ≤ G := by positivity
  have s6 : c1 / t * (8 * (Fintype.card E * Λ ^ 2 / R ^ 2) * M) ≤ 8 * c1 * A * (α * (2 * mu + 2 * δ) + G) := by
    have e1 : c1 / t * (8 * (Fintype.card E * Λ ^ 2 / R ^ 2) * M) = 8 * c1 * (Fintype.card E * Λ ^ 2) * (1 / (t * R ^ 2)) * M := by
      field_simp
    have e2 : 1 / (t * R ^ 2) * (R ^ 2 * g) = G := by rw [hG]; field_simp
    rw [e1]
    refine (mul_le_mul_of_nonneg_left s4 (by positivity)).trans (le_of_eq ?_)
    calc _ = 8 * c1 * A * (1 / (t * R ^ 2) * (2 * mu + 2 * δ) + 1 / (t * R ^ 2) * (R ^ 2 * g)) := by rw [hA]; ring
      _ = _ := by rw [e2, hR2]
  have s7 : dirF μ P w ≤ c1 * G := (hU v).trans (le_of_eq (by rw [hG]; ring))
  have s8 : c1 / t * (2 * g) = 2 * c1 * G := by rw [hG]; ring
  set Dq := dirF μ P u
  have hq : δ + G ≤ c2 * Dq := hv
  have hαδ : α * δ ≤ δ := mul_le_of_le_one_left hδ hα
  have hcA : 0 ≤ c1 * A := mul_nonneg hc1 hA0
  have hDq : 0 ≤ Dq := dirF_nonneg h u
  rw [mul_add] at s5
  have t1 : ∑ x, ∑ y, μ x * P x y * (a x y * u x ^ 2) ≤
      2 * δ + 48 * c1 * G + 128 * (c1 * A) * (α * (2 * mu + 2 * δ) + G) := by linarith
  have t2 : 128 * (c1 * A) * (α * (2 * mu + 2 * δ) + G) ≤ 256 * (c1 * A) * (α * mu) + 256 * (c1 * A) * (δ + G) := by
    nlinarith [mul_le_mul_of_nonneg_left hαδ hcA, mul_nonneg hcA hG0]
  have t3 : 2 * δ + 48 * c1 * G ≤ (2 + 48 * c1) * (δ + G) := by nlinarith [mul_nonneg hc1 hδ]
  have t4 : (2 + 48 * c1 + 256 * (c1 * A)) * (δ + G) ≤ (2 + 48 * c1 + 256 * (c1 * A)) * (c2 * Dq) :=
    mul_le_mul_of_nonneg_left hq (by positivity)
  have t5 : 0 ≤ (c1 * A) * (c2 * Dq) := mul_nonneg hcA (mul_nonneg hc2 hDq)
  have t6 : 0 ≤ (c1 * A) * Dq := mul_nonneg hcA hDq
  have t7 : 0 ≤ c2 * ((2 + 48 * c1 + 384 * (c1 * A)) * (α * mu)) := by positivity
  nlinarith

/-! ### Poincare inequality with density -/

section Group

variable {T : Type*} [Fintype T] [AddCommGroup T]

/-- Shift by a site. -/
def shF (b : E → T) (e : E) (x : T) : T := x + b e

lemma sum_shift (g : T → ℝ) (c : T) : ∑ x, g (x + c) = ∑ x, g x := Equiv.sum_comp (Equiv.addRight c) g

/-- A translation along a path of `k` steps. -/
lemma path_bound (b : E → T) (v : T → ℝ) (l : List E) :
    ∑ x, (v (x + (l.map b).sum) - v x) ^ 2 ≤ (l.length : ℝ) ^ 2 * gradF (shF b) v := by
  have h0 : ∀ e, ∑ x, (v (x + b e) - v x) ^ 2 ≤ gradF (shF b) v := fun e => by
    unfold gradF shF
    exact sum_le_sum fun x _ => single_le_sum (f := fun e => (v (x + b e) - v x) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ e)
  have hg := gradF_nonneg (shF b) v
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    set c := (l.map b).sum
    set k : ℝ := (l.length : ℝ) with hk
    have hk0 : 0 ≤ k := Nat.cast_nonneg _
    set g := gradF (shF b) v
    set p : T → ℝ := fun x => v (x + b e + c) - v (x + b e)
    set q : T → ℝ := fun x => v (x + b e) - v x
    have h1 : ∑ x, p x ^ 2 ≤ k ^ 2 * g := by
      have := sum_shift (fun x => (v (x + c) - v x) ^ 2) (b e)
      exact this.le.trans ih
    have h2 : ∑ x, q x ^ 2 ≤ g := h0 e
    have h3 : (∑ x, p x * q x) ^ 2 ≤ (k * g) ^ 2 := by
      refine (sum_mul_sq_le_sq_mul_sq univ p q).trans ?_
      calc _ ≤ k ^ 2 * g * g := mul_le_mul h1 h2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = _ := by ring
    have h4 : ∑ x, p x * q x ≤ k * g := (abs_le_of_sq_le_sq' h3 (by positivity)).2
    have e1 : ∀ x, (v (x + (b e + c)) - v x) ^ 2 = p x ^ 2 + 2 * (p x * q x) + q x ^ 2 := fun x => by
      simp only [p, q]; rw [← add_assoc]; ring
    simp only [e1, sum_add_distrib, ← mul_sum]
    push_cast
    nlinarith

/-- **Poincare inequality with density.** `B` is a set of translations, each reached by a path of at most `l` steps; at
least half of `x + B` is active, for every `x`. -/
theorem density_poincare [DecidableEq T] (b : E → T) (D B : Finset T) (hB : B.Nonempty) {l : ℕ}
    (hpath : ∀ c ∈ B, ∃ p : List E, (p.map b).sum = c ∧ p.length ≤ l)
    (hdens : ∀ x, B.card ≤ 2 * (B.filter fun c => x + c ∈ D).card) (v : T → ℝ) :
    ∑ x, v x ^ 2 ≤ 4 * (∑ x ∈ D, v x ^ 2 + (l : ℝ) ^ 2 * gradF (shF b) v) := by
  have hg := gradF_nonneg (shF b) v
  have hc : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have h1 : ∀ x, (B.card : ℝ) * v x ^ 2 ≤ ∑ c ∈ B, (4 * (if x + c ∈ D then v (x + c) ^ 2 else 0) + 4 * (v (x + c) - v x) ^ 2) := by
    intro x
    have h2 : (B.card : ℝ) ≤ 2 * ((B.filter fun c => x + c ∈ D).card : ℝ) := by exact_mod_cast hdens x
    calc _ ≤ 2 * ((B.filter fun c => x + c ∈ D).card : ℝ) * v x ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = ∑ c ∈ B, if x + c ∈ D then 2 * v x ^ 2 else 0 := by rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := by
          refine sum_le_sum fun c _ => ?_
          split_ifs
          · nlinarith [sq_nonneg (2 * v (x + c) - v x)]
          · positivity
  have h3 := sum_le_sum fun x (_ : x ∈ (univ : Finset T)) => h1 x
  rw [← mul_sum, sum_comm] at h3
  have h4 : ∀ c ∈ B, ∑ x, (4 * (if x + c ∈ D then v (x + c) ^ 2 else 0) + 4 * (v (x + c) - v x) ^ 2) ≤
      4 * (∑ x ∈ D, v x ^ 2 + (l : ℝ) ^ 2 * gradF (shF b) v) := by
    intro c hcB
    obtain ⟨p, hp, hl⟩ := hpath c hcB
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_shift (fun x => if x ∈ D then v x ^ 2 else 0) c, ← mul_add]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
    · rw [← sum_filter]; simp
    · have := path_bound b v p
      rw [hp] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ hg)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hl) 2
  have h5 := h3.trans (sum_le_sum h4)
  rw [sum_const, nsmul_eq_mul] at h5
  exact le_of_mul_le_mul_left h5 hc

end Group

end

end Anderson3D.Msd
