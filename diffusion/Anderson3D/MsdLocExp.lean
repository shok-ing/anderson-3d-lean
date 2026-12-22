import Anderson3D.MsdPot

/-!
# Locality of the remaining-time potential

Moment proof, step 10, for abstract data. `d` is a distance on the sites, `ν ≥ 0` a rate.

* `exp_comp`: if `Y = F + A Y` and `Y' = F' + A' Y'`, and `F'`, `A'` dominate `F`, `A` with the weight `exp (ν d)`, then `Y'` dominates
  `Y` with this weight. So the potential decays at the rate `ν` as soon as the weighted kernel is still a contraction.
* `Con.exp_weight`: this holds if the weight is close to one up to a distance `r₀` and the kernel has a small tail beyond `r₀`.
* `pot_sub_pot`: the difference of two potentials.
* **`pot_local`**: two kernels that differ on pairs of sites of `U` by at most `δ` in rows have almost the same potential in every row at distance at least `m` from
  the complement of `U`: the difference is at most `exp (-ν m) + δ` times row bounds.
-/

namespace Anderson3D.Msd

open Finset
open scoped BigOperators Matrix

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The kernel with the weight `exp (ν d)`. -/
def expK (ν : ℝ) (d : V → V → ℝ) (M : Matrix V V ℝ) : Matrix V V ℝ := fun i j => M i j * Real.exp (ν * d i j)

lemma expK_mul_diag (ν : ℝ) (d : V → V → ℝ) (M : Matrix V V ℝ) (b : V → ℝ) :
    expK ν d (M * Matrix.diagonal b) = expK ν d M * Matrix.diagonal b := by
  ext i j
  rw [Matrix.mul_diagonal]
  change (M * Matrix.diagonal b) i j * _ = M i j * Real.exp (ν * d i j) * b j
  rw [Matrix.mul_diagonal]; ring

/-- **Comparison with an exponential weight.** -/
theorem exp_comp {A A' F F' Y Y' : Matrix V V ℝ} {v : V → ℝ} {η ν : ℝ} {d : V → V → ℝ} (h' : Con A' v η) (hν : 0 ≤ ν)
    (hd : ∀ i j k, d i k ≤ d i j + d j k) (hA0 : ∀ i j, 0 ≤ A i j) (hA : ∀ i j, A i j * Real.exp (ν * d i j) ≤ A' i j)
    (hF : ∀ i j, F i j * Real.exp (ν * d i j) ≤ F' i j) (hY0 : ∀ i j, 0 ≤ Y i j) (hY : Y = F + A * Y) (hY' : Y' = F' + A' * Y')
    (i j : V) : Y i j * Real.exp (ν * d i j) ≤ Y' i j := by
  have h0 := h'.pos (y := fun i => Y' i j - Y i j * Real.exp (ν * d i j)) (fun i => ?_) i
  · linarith
  have e1 : Y i j = F i j + ∑ k, A i k * Y k j := by
    have := congrFun (congrFun hY i) j
    rwa [Matrix.add_apply, Matrix.mul_apply] at this
  have e2 : Y' i j = F' i j + ∑ k, A' i k * Y' k j := by
    have := congrFun (congrFun hY' i) j
    rwa [Matrix.add_apply, Matrix.mul_apply] at this
  have h1 : (∑ k, A i k * Y k j) * Real.exp (ν * d i j) ≤ ∑ k, A' i k * (Y k j * Real.exp (ν * d k j)) := by
    rw [sum_mul]
    refine sum_le_sum fun k _ => ?_
    have h2 : Real.exp (ν * d i j) ≤ Real.exp (ν * d i k) * Real.exp (ν * d k j) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_left (hd i k j) hν; linarith)
    calc _ ≤ A i k * Y k j * (Real.exp (ν * d i k) * Real.exp (ν * d k j)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (hA0 i k) (hY0 k j))
      _ = (A i k * Real.exp (ν * d i k)) * (Y k j * Real.exp (ν * d k j)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hA i k) (mul_nonneg (hY0 k j) (Real.exp_pos _).le)
  have h3 : ∑ k, A' i k * (Y' k j - Y k j * Real.exp (ν * d k j)) =
      ∑ k, A' i k * Y' k j - ∑ k, A' i k * (Y k j * Real.exp (ν * d k j)) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
  change ∑ k, A' i k * (Y' k j - Y k j * Real.exp (ν * d k j)) ≤ Y' i j - Y i j * Real.exp (ν * d i j)
  rw [h3, e2, e1, add_mul]
  linarith [hF i j]

/-- The resolvent decays. -/
lemma res_exp {A A' : Matrix V V ℝ} {v : V → ℝ} {η ν : ℝ} {d : V → V → ℝ} (h : Con A v η) (h' : Con A' v η) (hν : 0 ≤ ν)
    (hd : ∀ i j k, d i k ≤ d i j + d j k) (hd0 : ∀ i, d i i = 0) (hA : ∀ i j, A i j * Real.exp (ν * d i j) ≤ A' i j) (i j : V) :
    res A i j * Real.exp (ν * d i j) ≤ res A' i j := by
  refine exp_comp (F := 1) (F' := 1) h' hν hd h.nn hA (fun i j => ?_) h.res_nn (res_eq h.unit) (res_eq h'.unit) i j
  rw [Matrix.one_apply]
  split_ifs with hij
  · subst hij; simp [hd0]
  · simp

/-- The potential decays. -/
lemma pot_exp {M M' : Matrix V V ℝ} {b v : V → ℝ} {η ν : ℝ} {d : V → V → ℝ} (h : Con (M * Matrix.diagonal b) v η)
    (h' : Con (M' * Matrix.diagonal b) v η) (hν : 0 ≤ ν) (hd : ∀ i j k, d i k ≤ d i j + d j k) (hb : ∀ i, 0 ≤ b i)
    (hM0 : ∀ i j, 0 ≤ M i j) (hM : ∀ i j, M i j * Real.exp (ν * d i j) ≤ M' i j) (i j : V) :
    pot M b i j * Real.exp (ν * d i j) ≤ pot M' b i j := by
  refine exp_comp (F := M) (F' := M') h' hν hd h.nn (fun i j => ?_) hM (h.pot_nn hM0) (pot_eq h.unit) (pot_eq h'.unit) i j
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
  calc _ = M i j * Real.exp (ν * d i j) * b j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hM i j) (hb j)

/-- **The weighted kernel is still a contraction.** -/
theorem Con.exp_weight {A : Matrix V V ℝ} {v : V → ℝ} {η ν r₀ ε τ : ℝ} {d : V → V → ℝ} (h : Con A v η) (hν : 0 ≤ ν)
    (hε0 : 0 ≤ ε) (hε : Real.exp (ν * r₀) ≤ 1 + ε)
    (hτ : ∀ i, ∑ j, (if d i j ≤ r₀ then 0 else A i j * Real.exp (ν * d i j) * v j) ≤ τ * v i) (hsum : ε + τ ≤ η / 2) :
    Con (expK ν d A) v (η / 2) := by
  refine ⟨fun i j => mul_nonneg (h.nn i j) (Real.exp_pos _).le, h.v0, by linarith [h.η0], fun i => ?_⟩
  have h1 : ∀ j, A i j * Real.exp (ν * d i j) * v j ≤
      (1 + ε) * (A i j * v j) + if d i j ≤ r₀ then 0 else A i j * Real.exp (ν * d i j) * v j := fun j => by
    have h2 : 0 ≤ A i j * v j := mul_nonneg (h.nn i j) (h.v0 j).le
    have h0 : 0 ≤ 1 + ε := (Real.exp_pos _).le.trans hε
    split_ifs with hij
    · have h3 : Real.exp (ν * d i j) ≤ 1 + ε := (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hij hν)).trans hε
      have h4 := mul_le_mul_of_nonneg_left h3 h2
      linarith
    · linarith [mul_nonneg h0 h2]
  refine (sum_le_sum fun j _ => h1 j).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have h0 : 0 ≤ 1 + ε := (Real.exp_pos _).le.trans hε
  have h2 := mul_le_mul_of_nonneg_left (h.le i) h0
  have h3 : (1 + ε) * ((1 - η) * v i) + τ * v i ≤ (1 - η / 2) * v i := by
    have h4 : (1 + ε) * (1 - η) + τ ≤ 1 - η / 2 := by linarith [mul_nonneg hε0 h.η0.le]
    calc _ = ((1 + ε) * (1 - η) + τ) * v i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (h.v0 i).le
  linarith [hτ i]

/-! ### Two kernels that agree on a region -/

/-- **The difference of two potentials.** -/
theorem pot_sub_pot {M₁ M₂ : Matrix V V ℝ} {b₁ b₂ : V → ℝ} (h₁ : IsUnit (1 - M₁ * Matrix.diagonal b₁))
    (h₂ : IsUnit (1 - M₂ * Matrix.diagonal b₂)) :
    pot M₁ b₁ - pot M₂ b₂ = res (M₁ * Matrix.diagonal b₁) *
      ((M₁ - M₂) + (M₁ * Matrix.diagonal b₁ - M₂ * Matrix.diagonal b₂) * pot M₂ b₂) := by
  have e1 : (1 - M₁ * Matrix.diagonal b₁) * pot M₂ b₂ =
      M₂ - (M₁ * Matrix.diagonal b₁ - M₂ * Matrix.diagonal b₂) * pot M₂ b₂ := by
    have h3 := pot_eq h₂
    calc _ = pot M₂ b₂ - M₁ * Matrix.diagonal b₁ * pot M₂ b₂ := by noncomm_ring
      _ = (M₂ + M₂ * Matrix.diagonal b₂ * pot M₂ b₂) - M₁ * Matrix.diagonal b₁ * pot M₂ b₂ := by rw [← h3]
      _ = _ := by noncomm_ring
  have e2 : pot M₂ b₂ = res (M₁ * Matrix.diagonal b₁) *
      (M₂ - (M₁ * Matrix.diagonal b₁ - M₂ * Matrix.diagonal b₂) * pot M₂ b₂) := by
    rw [← e1, ← Matrix.mul_assoc, res_left h₁, Matrix.one_mul]
  calc _ = res (M₁ * Matrix.diagonal b₁) * M₁ - res (M₁ * Matrix.diagonal b₁) *
        (M₂ - (M₁ * Matrix.diagonal b₁ - M₂ * Matrix.diagonal b₂) * pot M₂ b₂) := by rw [← e2]; rfl
    _ = _ := by noncomm_ring

/-- **Locality of the potential.** -/
theorem pot_local {M₁ M₂ : Matrix V V ℝ} {b₁ b₂ v v₂ : V → ℝ} {η η' ν m L R β P δ : ℝ} {d : V → V → ℝ} {U : Finset V}
    (h₁ : Con (M₁ * Matrix.diagonal b₁) v η') (h₁' : Con (expK ν d M₁ * Matrix.diagonal b₁) v η')
    (h₂ : Con (M₂ * Matrix.diagonal b₂) v₂ η) (hν : 0 ≤ ν) (hd : ∀ i j k, d i k ≤ d i j + d j k) (hd0 : ∀ i, d i i = 0)
    (hdn : ∀ i j, 0 ≤ d i j) (hM₁ : ∀ i j, 0 ≤ M₁ i j) (hM₂ : ∀ i j, 0 ≤ M₂ i j) (hb₁ : ∀ i, 0 ≤ b₁ i) (hb₂ : ∀ i, 0 ≤ b₂ i)
    (hβ₁ : ∀ i, b₁ i ≤ β) (hβ₂ : ∀ i, b₂ i ≤ β) (hU : ∀ i ∈ U, ∑ j ∈ U, |M₁ i j - M₂ i j| ≤ δ) (hUb : ∀ i ∈ U, b₁ i = b₂ i) (hδ : 0 ≤ δ)
    (hL : ∀ i, ∑ j, res (expK ν d M₁ * Matrix.diagonal b₁) i j ≤ L)
    (hR : ∀ i, ∑ j, (M₁ i j + M₂ i j) * Real.exp (ν * d i j) ≤ R) (hP : ∀ i, ∑ j, pot M₂ b₂ i j ≤ P) {a : V}
    (ha : ∀ k ∉ U, m ≤ d a k) :
    ∑ j, |pot M₁ b₁ a j - pot M₂ b₂ a j| ≤ (Real.exp (-(ν * m)) * (L * R) + L * δ) * (1 + β * P) := by
  set L₁ := res (M₁ * Matrix.diagonal b₁) with hL₁
  set L' := res (expK ν d M₁ * Matrix.diagonal b₁) with hL'
  set Y := pot M₂ b₂ with hYdef
  have hβ0 : 0 ≤ β := (hb₁ a).trans (hβ₁ a)
  have hY0 : ∀ i j, 0 ≤ Y i j := h₂.pot_nn hM₂
  have hP0 : 0 ≤ P := (sum_nonneg fun j _ => hY0 a j).trans (hP a)
  have hR0 : 0 ≤ R := (sum_nonneg fun j _ => mul_nonneg (add_nonneg (hM₁ a j) (hM₂ a j)) (Real.exp_pos _).le).trans (hR a)
  have hLn : ∀ i j, 0 ≤ L₁ i j := h₁.res_nn
  have hLe : ∀ i j, L₁ i j * Real.exp (ν * d i j) ≤ L' i j := res_exp h₁ h₁' hν hd hd0 fun i j => by
    rw [← expK_mul_diag]; exact le_rfl
  let g : V → V → ℝ := fun i k => if i ∈ U ∧ k ∈ U then |M₁ i k - M₂ i k| else M₁ i k + M₂ i k
  have hg0 : ∀ i k, 0 ≤ g i k := fun i k => by
    simp only [g]; split_ifs; exacts [abs_nonneg _, add_nonneg (hM₁ i k) (hM₂ i k)]
  have hD : ∀ i k, |M₁ i k - M₂ i k| ≤ g i k := fun i k => by
    simp only [g]
    split_ifs with h
    · exact le_rfl
    · rw [abs_le]; constructor <;> linarith [hM₁ i k, hM₂ i k]
  have hN : ∀ i k, |M₁ i k * b₁ k - M₂ i k * b₂ k| ≤ g i k * β := fun i k => by
    simp only [g]
    split_ifs with h
    · rw [hUb k h.2, ← sub_mul, abs_mul, abs_of_nonneg (hb₂ k)]
      exact mul_le_mul_of_nonneg_left (hβ₂ k) (abs_nonneg _)
    · have t1 := mul_le_mul_of_nonneg_left (hβ₁ k) (hM₁ i k)
      have t2 := mul_le_mul_of_nonneg_left (hβ₂ k) (hM₂ i k)
      have t3 := mul_nonneg (hM₁ i k) (hb₁ k)
      have t4 := mul_nonneg (hM₂ i k) (hb₂ k)
      rw [abs_le]; constructor <;> linarith
  -- one entry
  have h1 : ∀ j, |pot M₁ b₁ a j - Y a j| ≤ ∑ i, L₁ a i * (g i j + ∑ k, g i k * β * Y k j) := fun j => by
    have h2 := congrFun (congrFun (pot_sub_pot h₁.unit h₂.unit) a) j
    rw [Matrix.sub_apply, Matrix.mul_apply] at h2
    rw [h2]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (hLn a i)]
    refine mul_le_mul_of_nonneg_left ?_ (hLn a i)
    rw [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply]
    refine (abs_add_le _ _).trans (add_le_add (hD i j) ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)))
    rw [abs_mul, abs_of_nonneg (hY0 k j), Matrix.sub_apply, Matrix.mul_diagonal, Matrix.mul_diagonal]
    exact mul_le_mul_of_nonneg_right (hN i k) (hY0 k j)
  -- the row
  have h3 : ∀ i, ∑ j, (g i j + ∑ k, g i k * β * Y k j) ≤ (∑ k, g i k) * (1 + β * P) := fun i => by
    rw [sum_add_distrib, sum_comm (s := (univ : Finset V)) (t := (univ : Finset V))]
    have t1 : ∑ k, ∑ j, g i k * β * Y k j ≤ ∑ k, g i k * β * P := sum_le_sum fun k _ => by
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hP k) (mul_nonneg (hg0 i k) hβ0)
    have t2 : ∑ k, g i k * β * P = (∑ k, g i k) * (β * P) := by
      rw [sum_mul]; exact sum_congr rfl fun k _ => by ring
    rw [t2] at t1
    linarith
  have h4 : ∀ i k, L₁ a i * g i k ≤ Real.exp (-(ν * m)) * (L' a i * ((M₁ i k + M₂ i k) * Real.exp (ν * d i k))) +
      L₁ a i * (if i ∈ U ∧ k ∈ U then |M₁ i k - M₂ i k| else 0) := fun i k => by
    have hM : 0 ≤ M₁ i k + M₂ i k := add_nonneg (hM₁ i k) (hM₂ i k)
    have h0 : 0 ≤ L' a i := h₁'.res_nn a i
    by_cases h : i ∈ U ∧ k ∈ U
    · simp only [g, h, and_self, ite_true]
      refine le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (mul_nonneg h0 (mul_nonneg hM (Real.exp_pos _).le)))
    · have hm : m ≤ d a i + d i k := by
        by_cases hi : i ∈ U
        · exact (ha k fun hk => h ⟨hi, hk⟩).trans (hd a i k)
        · linarith [ha i hi, hdn i k]
      have h5 : 1 ≤ Real.exp (-(ν * m)) * (Real.exp (ν * d a i) * Real.exp (ν * d i k)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.one_le_exp (by have := mul_le_mul_of_nonneg_left hm hν; linarith)
      have e : g i k = M₁ i k + M₂ i k := by simp only [g, h, ite_false]
      simp only [h, ite_false, mul_zero, add_zero]
      rw [e]
      have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg (hLn a i) hM)
      have h7 := mul_le_mul_of_nonneg_right (hLe a i)
        (mul_nonneg (Real.exp_pos (-(ν * m))).le (mul_nonneg hM (Real.exp_pos (ν * d i k)).le))
      calc _ = L₁ a i * (M₁ i k + M₂ i k) * 1 := by ring
        _ ≤ _ := h6
        _ = L₁ a i * Real.exp (ν * d a i) * (Real.exp (-(ν * m)) * ((M₁ i k + M₂ i k) * Real.exp (ν * d i k))) := by ring
        _ ≤ _ := h7
        _ = _ := by ring
  have hBP : 0 ≤ 1 + β * P := by positivity
  calc _ ≤ ∑ j, ∑ i, L₁ a i * (g i j + ∑ k, g i k * β * Y k j) := sum_le_sum fun j _ => h1 j
    _ = ∑ i, L₁ a i * ∑ j, (g i j + ∑ k, g i k * β * Y k j) := by
        rw [sum_comm]; exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
    _ ≤ ∑ i, L₁ a i * ((∑ k, g i k) * (1 + β * P)) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h3 i) (hLn a i)
    _ = (∑ i, ∑ k, L₁ a i * g i k) * (1 + β * P) := by
        rw [sum_mul]; refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hBP
        have hLr : ∀ i, L₁ a i ≤ L' a i := fun i => by
          refine le_trans ?_ (hLe a i)
          exact le_mul_of_one_le_right (hLn a i) (Real.one_le_exp (mul_nonneg hν (hdn a i)))
        have hL0 : ∑ i, L₁ a i ≤ L := (sum_le_sum fun i _ => hLr i).trans (hL a)
        have hU' : ∀ i, L₁ a i * ∑ k, (if i ∈ U ∧ k ∈ U then |M₁ i k - M₂ i k| else 0) ≤ L₁ a i * δ := fun i => by
          refine mul_le_mul_of_nonneg_left ?_ (hLn a i)
          by_cases hi : i ∈ U
          · simp only [hi, true_and]
            rw [← sum_filter, filter_mem_eq_inter, univ_inter]
            exact hU i hi
          · simp only [hi, false_and, ite_false, sum_const_zero]; exact hδ
        calc _ ≤ ∑ i, ∑ k, (Real.exp (-(ν * m)) * (L' a i * ((M₁ i k + M₂ i k) * Real.exp (ν * d i k))) +
              L₁ a i * (if i ∈ U ∧ k ∈ U then |M₁ i k - M₂ i k| else 0)) := sum_le_sum fun i _ => sum_le_sum fun k _ => h4 i k
          _ = Real.exp (-(ν * m)) * ∑ i, L' a i * ∑ k, (M₁ i k + M₂ i k) * Real.exp (ν * d i k) +
              ∑ i, L₁ a i * ∑ k, (if i ∈ U ∧ k ∈ U then |M₁ i k - M₂ i k| else 0) := by
              simp only [sum_add_distrib, mul_sum]
          _ ≤ Real.exp (-(ν * m)) * ∑ i, L' a i * R + ∑ i, L₁ a i * δ := by
              refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (Real.exp_pos _).le)
                (sum_le_sum fun i _ => hU' i)
              exact mul_le_mul_of_nonneg_left (hR i) (h₁'.res_nn a i)
          _ ≤ _ := by
              rw [← sum_mul, ← sum_mul]
              exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hL a) hR0) (Real.exp_pos _).le)
                (mul_le_mul_of_nonneg_right hL0 hδ)

end

end Anderson3D.Msd
