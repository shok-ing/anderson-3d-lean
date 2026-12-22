import Anderson3D.GapAReset2Log

/-!
# Stored reset, part 1: the iteration

* `iterate_precision`: an approximate half-step map with error `t^5500`, started within `κ / log (2/t)`
  of a root, is within `t^5000` of the root after `resetDepth C₁ t` steps.
* `iterate_agree`: a finite-range map and any map which agrees with it near `y` have the same iterates
  at `y`, for as many steps as the range permits.
-/

namespace Anderson3D.GapLoc

open scoped BigOperators Matrix
open Anderson3D Anderson3D.ResetGeom Anderson3D.ResetGeom.ResetParams Anderson3D.GapAReset2

noncomputable section

/-- Number of half-steps of a stored reset. -/
def resetDepth (C₁ t : ℝ) : ℕ := ⌈8000 * Real.log (2 / t)⌉₊ * ⌈C₁ * Real.log (2 / t)⌉₊

lemma half_pow_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 4) :
    (1 / 2 : ℝ) ^ ⌈8000 * Real.log (2 / t)⌉₊ ≤ t ^ (5000 : ℕ) / 4 := by
  have hℓ : 0 ≤ Real.log (2 / t) := by linarith [log_two_div_ge ht (by linarith)]
  have h1 := Nat.le_ceil (8000 * Real.log (2 / t))
  have h2 : (1 / 2 : ℝ) ^ ⌈8000 * Real.log (2 / t)⌉₊ =
      Real.exp (-(Real.log 2 * (⌈8000 * Real.log (2 / t)⌉₊ : ℝ))) := by
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log two_pos]; norm_num,
      ← Real.exp_nat_mul]
    congr 1; ring
  have h3 : t ^ (5001 : ℕ) = Real.exp (5001 * Real.log t) := by
    rw [← Real.exp_log ht, ← Real.exp_nat_mul, Real.log_exp]; norm_num
  have h4 : Real.log (2 / t) = Real.log 2 - Real.log t := Real.log_div two_ne_zero ht.ne'
  have h5 := Real.log_two_gt_d9
  have h6 : Real.log t ≤ 0 := Real.log_nonpos ht.le (by linarith)
  have h7 : (1 / 2 : ℝ) ^ ⌈8000 * Real.log (2 / t)⌉₊ ≤ t ^ (5001 : ℕ) := by
    rw [h2, h3]
    refine Real.exp_le_exp.2 ?_
    have h8 : 0.69 * (8000 * Real.log (2 / t)) ≤ Real.log 2 * (⌈8000 * Real.log (2 / t)⌉₊ : ℝ) :=
      mul_le_mul (by linarith) h1 (by positivity) (by linarith)
    have h9 : Real.log 2 ≤ Real.log (2 / t) := by rw [h4]; linarith
    linarith
  refine h7.trans ?_
  rw [pow_succ]
  have := pow_pos ht 5000
  nlinarith

/-- One block of the iteration. -/
theorem block_step {C C_Q ε θ b₀ r_max : ℝ} {m : ℕ} (hC1 : 1 ≤ C) (hCQ : 0 ≤ C_Q) (hε : 0 ≤ ε)
    (hθ : θ ≤ 1 / 4) (hb₀ : 0 ≤ b₀) (hmεb : (m : ℝ) * ε ≤ b₀) (hrb : 4 * C * b₀ ≤ r_max)
    (hmb : (m : ℝ) * b₀ * (32 * C ^ 3 * (C_Q + 1)) ≤ 1 / 2)
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] (Φ Φhat : (Ω → ℂ) → (Ω → ℂ)) (r_star : Ω → ℂ)
    (Lm : Matrix Ω Ω ℂ) (hLj : ∀ j ≤ m, ∀ v : Ω → ℂ, ‖(Lm ^ j) *ᵥ v‖ ≤ C * ‖v‖)
    (hLm : ∀ v : Ω → ℂ, ‖(Lm ^ m) *ᵥ v‖ ≤ θ * ‖v‖)
    (htaylor : ∀ e : Ω → ℂ, ‖e‖ ≤ r_max → ‖Φ (r_star + e) - r_star - Lm *ᵥ e‖ ≤ C_Q * ‖e‖ ^ 2)
    (happrox : ∀ e : Ω → ℂ, ‖e‖ ≤ r_max → ‖Φhat (r_star + e) - Φ (r_star + e)‖ ≤ ε)
    (x : Ω → ℂ) (hx : ‖x - r_star‖ ≤ b₀) :
    ‖(Φhat^[m]) x - r_star‖ ≤ 1 / 2 * ‖x - r_star‖ +
      C * (m : ℝ) * (8 * C_Q * C ^ 2 * (m * ε) ^ 2 + ε) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hC0 : 0 < C := by linarith
  set β := ‖x - r_star‖ with hβ
  have hβ0 : 0 ≤ β := norm_nonneg _
  set X := β + m * ε with hX
  have hX0 : 0 ≤ X := by positivity
  have hX2 : X ≤ 2 * b₀ := by rw [hX]; linarith
  have hball : 2 * C * X ≤ r_max := by
    calc 2 * C * X ≤ 2 * C * (2 * b₀) := mul_le_mul_of_nonneg_left hX2 (by positivity)
      _ = 4 * C * b₀ := by ring
      _ ≤ _ := hrb
  have hmQ : (m : ℝ) * b₀ * (32 * C ^ 3 * C_Q) ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hmb
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hslack : C * (m : ℝ) * C_Q * (2 * C * X) ^ 2 ≤ C * X := by
    have h1 : C * (m : ℝ) * C_Q * (2 * C * X) ^ 2 = (4 * C ^ 3 * C_Q * m * X) * X := by ring
    have h2 : 4 * C ^ 3 * C_Q * m * X ≤ 4 * C ^ 3 * C_Q * m * (2 * b₀) :=
      mul_le_mul_of_nonneg_left hX2 (by positivity)
    have h3 : 4 * C ^ 3 * C_Q * m * X ≤ C := by linarith
    rw [h1]; exact mul_le_mul_of_nonneg_right h3 hX0
  have key := (stored_reset_single_block_bound Φ Φhat r_star Lm m (C_L := C) (θ_m := θ)
    (C_Q := C_Q) (ε_loc := ε) (r_max := r_max) (b := β) hC1 hCQ hε hLj hLm htaylor happrox
    hball hslack x le_rfl).2
  have hit : ∀ k : ℕ, (Nat.rec x (fun _ prev => Φhat prev) k : Ω → ℂ) = (Φhat^[k]) x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]
  simp only [hit] at key
  refine key.trans ?_
  have h1 : (2 * C * X) ^ 2 ≤ 8 * C ^ 2 * (β ^ 2 + (m * ε) ^ 2) := by
    have : X ^ 2 ≤ 2 * (β ^ 2 + (m * ε) ^ 2) := by rw [hX]; nlinarith [sq_nonneg (β - m * ε)]
    calc (2 * C * X) ^ 2 = 4 * C ^ 2 * X ^ 2 := by ring
      _ ≤ 4 * C ^ 2 * (2 * (β ^ 2 + (m * ε) ^ 2)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have h2 : C * m * (C_Q * (2 * C * X) ^ 2 + ε) ≤
      (8 * C ^ 3 * C_Q * m * β) * β + C * (m : ℝ) * (8 * C_Q * C ^ 2 * (m * ε) ^ 2 + ε) := by
    calc C * m * (C_Q * (2 * C * X) ^ 2 + ε)
        ≤ C * m * (C_Q * (8 * C ^ 2 * (β ^ 2 + (m * ε) ^ 2)) + ε) :=
          mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_left h1 hCQ]) (by positivity)
      _ = _ := by ring
  have h3 : 8 * C ^ 3 * C_Q * m * β ≤ 1 / 4 := by
    have : 8 * C ^ 3 * C_Q * m * β ≤ 8 * C ^ 3 * C_Q * m * b₀ :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    linarith
  have h4 := mul_le_mul_of_nonneg_right h3 hβ0
  have h5 : θ * β ≤ 1 / 4 * β := mul_le_mul_of_nonneg_right hθ hβ0
  linarith

/-- The numbers of the iteration, with `ε` the step error and `q` the final precision. -/
lemma reset_numbers {C C_Q A κ D F t ℓ ε q m : ℝ} (hC1 : 1 ≤ C) (hCQ : 0 ≤ C_Q) (hA2 : 2 ≤ A)
    (hD : D = 64 * C ^ 3 * (C_Q + 1) * A) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hκD : κ * D ≤ 1)
    (hF : F = C * (2 * A) * (8 * C_Q * C ^ 2 * (2 * A) ^ 2 + 1)) (ht : 0 < t) (ht1 : t ≤ 1)
    (htκ : t * (4 * A) ≤ κ) (htF : t * (4 * F) ≤ 1) (hℓ0 : 1 / 2 ≤ ℓ) (hℓt : t * ℓ ≤ 2) (hm0 : 0 ≤ m)
    (hmℓ : m ≤ A * ℓ) (hε : 0 < ε) (hq : 0 < q) (hεq : ε ≤ t * t * q) (hqt : q ≤ t * t) :
    m * ε ≤ κ / ℓ ∧ κ / ℓ ≤ 2 * κ ∧ m * (κ / ℓ) * (32 * C ^ 3 * (C_Q + 1)) ≤ 1 / 2 ∧
      C * m * (8 * C_Q * C ^ 2 * (m * ε) ^ 2 + ε) ≤ q / 4 ∧ q / 4 ≤ κ / ℓ / 2 := by
  have hℓ : 0 < ℓ := by linarith
  have hC0 : 0 < C := by linarith
  have hA0 : 0 < A := by linarith
  have hmt : m * t ≤ 2 * A := by nlinarith
  have hq1 : q ≤ 1 := hqt.trans (by nlinarith)
  have hmε : m * ε ≤ 2 * A * (t * q) := by
    calc m * ε ≤ m * (t * t * q) := mul_le_mul_of_nonneg_left hεq hm0
      _ = (m * t) * (t * q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmt (by positivity)
  set b₀ := κ / ℓ with hb₀
  have hb₀0 : 0 < b₀ := by positivity
  have hb₀ℓ : b₀ * ℓ = κ := div_mul_cancel₀ _ hℓ.ne'
  have hb₀t : κ * t / 2 ≤ b₀ := by rw [hb₀, le_div_iff₀ hℓ]; nlinarith
  refine ⟨?_, by nlinarith, ?_, ?_, ?_⟩
  · refine hmε.trans (le_trans ?_ hb₀t)
    have h1 : t * q ≤ t * t := mul_le_mul_of_nonneg_left (hqt.trans (by nlinarith)) ht.le
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * A by linarith),
      mul_le_mul_of_nonneg_right htκ ht.le]
  · have h1 : m * b₀ ≤ A * κ := by
      calc m * b₀ ≤ A * ℓ * b₀ := mul_le_mul_of_nonneg_right hmℓ hb₀0.le
        _ = A * κ := by rw [← hb₀ℓ]; ring
    calc m * b₀ * (32 * C ^ 3 * (C_Q + 1)) ≤ A * κ * (32 * C ^ 3 * (C_Q + 1)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = κ * D / 2 := by rw [hD]; ring
      _ ≤ 1 / 2 := by linarith
  · have h1 : (m * ε) ^ 2 ≤ (2 * A) ^ 2 * ε := by
      refine le_of_mul_le_mul_right ?_ (show 0 < t * t by positivity)
      have h2 : (m * t) ^ 2 ≤ (2 * A) ^ 2 := pow_le_pow_left₀ (by positivity) hmt 2
      have h3 : ε ≤ t * t := hεq.trans (by nlinarith [mul_pos ht ht])
      calc (m * ε) ^ 2 * (t * t) = (m * t) ^ 2 * (ε * ε) := by ring
        _ ≤ (2 * A) ^ 2 * (ε * (t * t)) :=
            mul_le_mul h2 (mul_le_mul_of_nonneg_left h3 hε.le) (by positivity) (by positivity)
        _ = _ := by ring
    calc C * m * (8 * C_Q * C ^ 2 * (m * ε) ^ 2 + ε)
        ≤ C * m * (8 * C_Q * C ^ 2 * ((2 * A) ^ 2 * ε) + ε) :=
          mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 8 * C_Q * C ^ 2 by positivity)])
            (by positivity)
      _ = (C * (8 * C_Q * C ^ 2 * (2 * A) ^ 2 + 1)) * (m * ε) := by ring
      _ ≤ (C * (8 * C_Q * C ^ 2 * (2 * A) ^ 2 + 1)) * (2 * A * (t * q)) :=
          mul_le_mul_of_nonneg_left hmε (by positivity)
      _ = t * (4 * F) * (q / 4) := by rw [hF]; ring
      _ ≤ 1 * (q / 4) := mul_le_mul_of_nonneg_right htF (by positivity)
      _ = _ := one_mul _
  · have h3 : t ≤ κ := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 ht.le
    linarith

lemma pow_split {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (a b : ℕ) (h : a + 2 ≤ b) :
    t ^ b ≤ t * t * t ^ a := by
  have h1 := pow_le_pow_of_le_one ht.le ht1 h
  rw [pow_add] at h1
  linarith [h1, show t ^ a * t ^ 2 = t * t * t ^ a by ring]

/-- **Precision of an approximate reset iteration.** -/
theorem iterate_precision (C_L C_Q C₁ r_max : ℝ) (hCQ : 0 ≤ C_Q) (hC₁ : 0 < C₁) (hr : 0 < r_max) :
    ∃ κ t₀ : ℝ, 0 < κ ∧ 0 < t₀ ∧ t₀ ≤ 1 / 4 ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] (Φ Φhat : (Ω → ℂ) → (Ω → ℂ)) (r_star : Ω → ℂ)
        (Lm : Matrix Ω Ω ℂ),
        (∀ j ≤ ⌈C₁ * Real.log (2 / t)⌉₊, ∀ v : Ω → ℂ, ‖(Lm ^ j) *ᵥ v‖ ≤ C_L * ‖v‖) →
        (∀ v : Ω → ℂ, ‖(Lm ^ ⌈C₁ * Real.log (2 / t)⌉₊) *ᵥ v‖ ≤ t ^ 1 * ‖v‖) →
        (∀ e : Ω → ℂ, ‖e‖ ≤ r_max → ‖Φ (r_star + e) - r_star - Lm *ᵥ e‖ ≤ C_Q * ‖e‖ ^ 2) →
        (∀ e : Ω → ℂ, ‖e‖ ≤ r_max → ‖Φhat (r_star + e) - Φ (r_star + e)‖ ≤ t ^ (5500 : ℕ)) →
        ∀ r_init : Ω → ℂ, ‖r_init - r_star‖ ≤ κ / Real.log (2 / t) →
          ‖(Φhat^[resetDepth C₁ t]) r_init - r_star‖ ≤ t ^ (5000 : ℕ) := by
  have hC1 : 1 ≤ max C_L 1 := le_max_right _ _
  have hCL : C_L ≤ max C_L 1 := le_max_left _ _
  generalize max C_L 1 = C at hC1 hCL
  have hC0 : 0 < C := by linarith
  obtain ⟨A, hA⟩ : ∃ A, A = C₁ + 2 := ⟨_, rfl⟩
  have hA2 : 2 ≤ A := by linarith
  obtain ⟨D, hD⟩ : ∃ D, D = 64 * C ^ 3 * (C_Q + 1) * A := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  obtain ⟨F, hF⟩ : ∃ F, F = C * (2 * A) * (8 * C_Q * C ^ 2 * (2 * A) ^ 2 + 1) := ⟨_, rfl⟩
  have hF0 : 0 < F := by rw [hF]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min 1 (min (r_max / (8 * C)) (1 / D)) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ1 : κ ≤ 1 := by rw [hκ]; exact min_le_left _ _
  have hκr : κ * (8 * C) ≤ r_max := by
    rw [← le_div_iff₀ (by positivity), hκ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hκD : κ * D ≤ 1 := by
    rw [← le_div_iff₀ hD0, hκ]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨κ, min (1 / 4) (min (κ / (4 * A)) (1 / (4 * F))), hκ0, by positivity, min_le_left _ _, ?_⟩
  intro t ht htt Ω _ _ Φ Φhat r_star Lm hLj hLm htaylor happrox r_init hinit
  simp only [le_min_iff] at htt
  obtain ⟨ht4, htκ, htF⟩ := htt
  rw [le_div_iff₀ (by positivity)] at htκ htF
  have ht1 : t ≤ 1 := by linarith
  have hℓ1 := log_two_div_ge ht ht1
  have hq5 := half_pow_le ht ht4
  have hε0 : 0 < t ^ (5500 : ℕ) := pow_pos ht _
  have hq0 : 0 < t ^ (5000 : ℕ) := pow_pos ht _
  have hεq := pow_split ht ht1 5000 5500 (by norm_num)
  have hqt : t ^ (5000 : ℕ) ≤ t * t := by
    have := pow_split ht ht1 0 5000 (by norm_num); rwa [pow_zero, mul_one] at this
  have hmℓ : (⌈C₁ * Real.log (2 / t)⌉₊ : ℝ) ≤ A * Real.log (2 / t) := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ C₁ * Real.log (2 / t) by positivity)).le
    rw [hA]; linarith
  obtain ⟨h1, h2, h3, h4, h5⟩ := reset_numbers hC1 hCQ hA2 hD hκ0 hκ1 hκD hF ht ht1 htκ htF hℓ1
    (mul_log_two_div_le ht) (Nat.cast_nonneg _) hmℓ hε0 hq0 hεq hqt
  have hb0 : 0 < κ / Real.log (2 / t) := by positivity
  refine stored_reset_precision_t5000 Φhat r_star r_init ⌈C₁ * Real.log (2 / t)⌉₊
    ⌈8000 * Real.log (2 / t)⌉₊ (t := t) (θ_eff := 1 / 2) (b₀ := κ / Real.log (2 / t))
    (δ_block := C * (⌈C₁ * Real.log (2 / t)⌉₊ : ℝ) *
      (8 * C_Q * C ^ 2 * ((⌈C₁ * Real.log (2 / t)⌉₊ : ℝ) * t ^ (5500 : ℕ)) ^ 2 + t ^ (5500 : ℕ)))
    (by norm_num) (by norm_num) ?_ hinit ?_ ?_ ?_
  · generalize t ^ (5500 : ℕ) = ε at hε0; positivity
  · generalize t ^ (5500 : ℕ) = ε at hε0 h1 happrox
    exact fun x hx => block_step hC1 hCQ hε0.le (by rw [pow_one]; exact ht4) hb0.le h1
      (by nlinarith) h3 Φ Φhat r_star Lm
      (fun j hj v => (hLj j hj v).trans (mul_le_mul_of_nonneg_right hCL (norm_nonneg _)))
      hLm htaylor happrox x hx
  · linarith
  · generalize t ^ (5000 : ℕ) = q at hq5 hq0 h4 ⊢
    have h6 := mul_le_mul hq5 (show κ / Real.log (2 / t) ≤ 2 by linarith) hb0.le (by positivity)
    generalize C * _ * _ = δb at h4 ⊢
    rw [show δb / (1 - 1 / 2) = 2 * δb by ring]
    linarith

/-- **Finite range.**  `F` reads at `x` only the values within distance `n`; `G` agrees with `F` at the
points within `R` of `y`.  Then the iterates agree at `x` for `k` steps if `dist y x + k n ≤ R`. -/
theorem iterate_agree {X : Type} (d : X → X → ℝ) (hd : ∀ x y z, d x z ≤ d x y + d y z)
    (F G : (X → ℂ) → (X → ℂ)) (y : X) {n R : ℝ} (hn : 0 ≤ n)
    (hF : ∀ r r' x, (∀ v, d x v ≤ n → r v = r' v) → F r x = F r' x)
    (hG : ∀ r x, d y x ≤ R → G r x = F r x) (r₀ : X → ℂ) :
    ∀ (k : ℕ) (x : X), d y x + k * n ≤ R → (G^[k]) r₀ x = (F^[k]) r₀ x := by
  intro k
  induction k with
  | zero => intro x _; rfl
  | succ k ih =>
    intro x hx
    push_cast at hx
    have hkn : 0 ≤ (k : ℝ) * n := by positivity
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hG _ x (by linarith)]
    exact hF _ _ x fun v hv => ih v (by linarith [hd y x v])

end

end Anderson3D.GapLoc
