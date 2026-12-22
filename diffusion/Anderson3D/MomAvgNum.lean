import Anderson3D.MomAvgEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Steps 24 to 26: the choice of the parameters

`exists_params`: for a scale `exp ℓ`, a clock `t = exp (-Sg)` and `y ≤ min Sg (ℓ ^ a)` with `y ≥ ℓ / 20` there are an order
`r`, a number `N` of shells and the other parameters of `height_avg`, such that both error factors are at most `exp (-10 ℓ)`.
The order satisfies `2 r ≤ K₀ Sg ^ (1 - 1 / a)`, where `K₀` does not depend on the constant `CA` of Theorem A. The moment
in Theorem A enters as `(CA * (2 r)) ^ (CA * (2 r))`, without a factor that depends on `Sg`.
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.Msd

open Filter Topology

noncomputable section

lemma pw {x W : ℝ} (hx : 0 ≤ x) (hxW : x ≤ W) (hW : 1 ≤ W) (k : ℕ) : x ^ k ≤ Real.exp (k * Real.log W) := by
  rw [← Real.log_pow, Real.exp_log (by positivity)]
  exact pow_le_pow_left₀ hx hxW k

lemma pwr {x W : ℝ} (hx : 0 ≤ x) (hxW : x ≤ W) (hW : 1 ≤ W) {k : ℝ} (hk : 0 ≤ k) : x ^ k ≤ Real.exp (k * Real.log W) := by
  refine (Real.rpow_le_rpow hx hxW hk).trans (le_of_eq ?_)
  rw [Real.rpow_def_of_pos (by linarith), mul_comm]

set_option maxHeartbeats 600000 in
/-- The factor of `block_avg` for the chosen parameters. -/
lemma blockF_le {c C h₀ Cm CA aκ B' W ℓ y sc C2 : ℝ} {r N : ℕ} (hc : 0 < c) (hC1 : 1 ≤ C) (hCm : 0 ≤ Cm) (hCA : 1 ≤ CA)
    (haκ : 0 ≤ aκ) (hB' : B' = 30 * (1 / c) * (C + 1) ^ 2 * (4 * kR C h₀)) (hW : 1 ≤ W) (hr1 : 1 ≤ r)
    (w1 : (r : ℝ) + 1 ≤ W) (w2 : B' ≤ W) (w3 : N * aκ ≤ W) (w4 : CA * (2 * r) ≤ W) (w5 : 2 * (C / c + 1) ≤ W)
    (w6 : 8 * kS c C h₀ * Cm ≤ W) (w7 : 1 + 2 * C2 * y ≤ W) (hℓ : 0 ≤ ℓ) (hC2 : 0 ≤ C2 * y) (hsc0 : 0 ≤ sc) (hsc : sc ≤ Real.exp (C2 * y))
    (hlog : (9 + 2 * CA) * Real.log W ≤ ℓ / 8) (hrl : 4 * (C2 * y) + 40 * ℓ ≤ r * ℓ) :
    blockF c C h₀ Cm (N * (aκ * Real.exp (-ℓ))) (Real.exp (-(ℓ / 2))) (Real.exp (ℓ / 24)) (4 * kR C h₀ * Real.exp (ℓ / 24) ^ 3)
      ((CA * (2 * r)) ^ (CA * (2 * r))) sc r ≤ 2 * Real.exp (-(12 * ℓ)) := by
  have hK1 : 1 ≤ kR C h₀ := kR_one C h₀
  have hK0 : 0 < kR C h₀ := by linarith
  have hC0 : 0 < C := by linarith
  have hS0 := kS_nonneg (c := c) (C := C) h₀
  set Λ := Real.log W with hΛ
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg hW
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hB0 : 0 ≤ B' := by rw [hB']; positivity
  have eW : Real.exp Λ = W := Real.exp_log (by linarith)
  -- the pieces of the first term
  have eM : 30 * (1 / c) * (C + 1) ^ 2 * (4 * kR C h₀ * Real.exp (ℓ / 24) ^ 3) = B' * Real.exp (ℓ / 8) := by
    rw [hB', ← Real.exp_nat_mul]; push_cast; rw [show 3 * (ℓ / 24) = ℓ / 8 by ring]; ring
  have p1 : ((r.factorial : ℕ) : ℝ) ≤ Real.exp (r * Λ) := by
    refine le_trans ?_ (pw hr0 (by linarith : (r : ℝ) ≤ W) hW r)
    exact_mod_cast r.factorial_le_pow
  have p2 : (B' * Real.exp (ℓ / 8)) ^ (r + 1) ≤ Real.exp ((r + 1) * Λ + (r + 1) * (ℓ / 8)) := by
    rw [mul_pow, Real.exp_add]
    refine mul_le_mul ?_ (le_of_eq ?_) (by positivity) (Real.exp_pos _).le
    · have := pw hB0 w2 hW (r + 1); push_cast at this; exact this
    · rw [← Real.exp_nat_mul]; push_cast; ring
  have p3 : sc * r.factorial * (B' * Real.exp (ℓ / 8)) ^ (r + 1) ≤
      Real.exp (C2 * y + r * Λ + ((r + 1) * Λ + (r + 1) * (ℓ / 8))) := by
    rw [Real.exp_add, Real.exp_add]
    exact mul_le_mul (mul_le_mul hsc p1 (Nat.cast_nonneg _) (Real.exp_pos _).le) p2 (by positivity) (by positivity)
  have p4 : (sc * r.factorial * (B' * Real.exp (ℓ / 8)) ^ (r + 1)) ^ 2 ≤
      Real.exp (2 * (C2 * y + r * Λ + ((r + 1) * Λ + (r + 1) * (ℓ / 8)))) := by
    refine (pow_le_pow_left₀ (by positivity) p3 2).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; push_cast; rfl
  have l1 : Real.exp (-(ℓ / 2)) ^ (2 * r) = Real.exp (-(r * ℓ)) := by
    rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
  have a1 : 0 ≤ CA * (2 * (r : ℝ)) := by positivity
  have p5 : Real.exp (-(ℓ / 2)) ^ (2 * r) * (C / c) + (Real.exp (-(ℓ / 2)) ^ (2 * r))⁻¹ *
      ((N * (aκ * Real.exp (-ℓ))) ^ (2 * r) * (CA * (2 * r)) ^ (CA * (2 * r))) ≤
      (C / c + 1) * Real.exp (-(r * ℓ) + (2 * r * Λ + CA * (2 * r) * Λ)) := by
    have q1 : (N * (aκ * Real.exp (-ℓ))) ^ (2 * r) ≤ Real.exp (2 * r * Λ - 2 * (r * ℓ)) := by
      have q2 := pw (by positivity : (0 : ℝ) ≤ N * aκ) w3 hW (2 * r)
      have q3 : (N * (aκ * Real.exp (-ℓ))) ^ (2 * r) = (N * aκ) ^ (2 * r) * Real.exp (-(2 * (r * ℓ))) := by
        rw [← mul_assoc, mul_pow, ← Real.exp_nat_mul]; push_cast; congr 2; ring
      rw [q3, sub_eq_add_neg, Real.exp_add]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      push_cast at q2; exact q2
    have q4 := pwr a1 w4 hW a1
    rw [l1, ← Real.exp_neg, neg_neg, add_mul, one_mul]
    refine add_le_add ?_ ?_
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_add_of_nonneg_right (by positivity))) (by positivity)
    · calc _ ≤ Real.exp (r * ℓ) * (Real.exp (2 * r * Λ - 2 * (r * ℓ)) * Real.exp (CA * (2 * r) * Λ)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul q1 q4 (Real.rpow_nonneg a1 _) (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have t1 : 2 * (sc * r.factorial * (30 * (1 / c) * (C + 1) ^ 2 * (4 * kR C h₀ * Real.exp (ℓ / 24) ^ 3)) ^ (r + 1)) ^ 2 *
      (Real.exp (-(ℓ / 2)) ^ (2 * r) * (C / c) + (Real.exp (-(ℓ / 2)) ^ (2 * r))⁻¹ *
      ((N * (aκ * Real.exp (-ℓ))) ^ (2 * r) * (CA * (2 * r)) ^ (CA * (2 * r)))) ≤ Real.exp (-(12 * ℓ)) := by
    rw [eM]
    have g1 : 0 ≤ C / c + 1 := by positivity
    calc _ ≤ 2 * Real.exp (2 * (C2 * y + r * Λ + ((r + 1) * Λ + (r + 1) * (ℓ / 8)))) *
          ((C / c + 1) * Real.exp (-(r * ℓ) + (2 * r * Λ + CA * (2 * r) * Λ))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left p4 (by norm_num)) p5 ?_ (by positivity)
          have := Real.rpow_nonneg a1 (CA * (2 * (r : ℝ)))
          positivity
      _ = (2 * (C / c + 1)) * (Real.exp (2 * (C2 * y + r * Λ + ((r + 1) * Λ + (r + 1) * (ℓ / 8)))) *
          Real.exp (-(r * ℓ) + (2 * r * Λ + CA * (2 * r) * Λ))) := by ring
      _ ≤ Real.exp Λ * (Real.exp (2 * (C2 * y + r * Λ + ((r + 1) * Λ + (r + 1) * (ℓ / 8)))) *
          Real.exp (-(r * ℓ) + (2 * r * Λ + CA * (2 * r) * Λ))) := mul_le_mul_of_nonneg_right (by rw [eW]; exact w5) (by positivity)
      _ ≤ _ := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have k1 : (r : ℝ) * ((9 + 2 * CA) * Λ) ≤ r * (ℓ / 8) := mul_le_mul_of_nonneg_left hlog hr0
          have k2 : Λ ≤ r * Λ := le_mul_of_one_le_left hΛ0 hr1'
          linarith
  have hlog9 : 9 * Λ ≤ ℓ / 8 := by linarith [mul_nonneg (zero_le_one.trans hCA) hΛ0]
  have t2 : (r + 1) * (8 * kS c C h₀ * Cm / (Real.exp (ℓ / 24) ^ 300 * (4 * kR C h₀ * Real.exp (ℓ / 24) ^ 3) ^ 2)) * Real.log (1 + sc ^ 2) ≤
      Real.exp (-(12 * ℓ)) := by
    have g1 : Real.log (1 + sc ^ 2) ≤ W := by
      have h1 : 1 + sc ^ 2 ≤ Real.exp (1 + 2 * C2 * y) := by
        have h2 : sc ^ 2 ≤ Real.exp (2 * (C2 * y)) := by
          refine (pow_le_pow_left₀ hsc0 hsc 2).trans (le_of_eq ?_)
          rw [← Real.exp_nat_mul]; push_cast; rfl
        have h3 : 1 ≤ Real.exp (2 * (C2 * y)) := Real.one_le_exp (by linarith)
        have h4 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
        rw [show 1 + 2 * C2 * y = 1 + 2 * (C2 * y) by ring, Real.exp_add]
        nlinarith
      exact ((Real.log_le_log (by positivity) h1).trans (le_of_eq (Real.log_exp _))).trans w7
    have g0 : 0 ≤ Real.log (1 + sc ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg sc])
    have g2 : Real.exp (25 / 2 * ℓ) ≤ Real.exp (ℓ / 24) ^ 300 * (4 * kR C h₀ * Real.exp (ℓ / 24) ^ 3) ^ 2 := by
      have h1 : Real.exp (ℓ / 24) ^ 300 = Real.exp (25 / 2 * ℓ) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have h2 : 1 ≤ 4 * kR C h₀ * Real.exp (ℓ / 24) ^ 3 := by
        have : 1 ≤ Real.exp (ℓ / 24) ^ 3 := one_le_pow₀ (Real.one_le_exp (by positivity))
        nlinarith
      rw [h1]
      exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ h2)
    have g3 : 8 * kS c C h₀ * Cm / (Real.exp (ℓ / 24) ^ 300 * (4 * kR C h₀ * Real.exp (ℓ / 24) ^ 3) ^ 2) ≤ W * Real.exp (-(25 / 2 * ℓ)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div₀ (by linarith) w6 (Real.exp_pos _) g2
    calc _ ≤ W * (W * Real.exp (-(25 / 2 * ℓ))) * W := by
          refine mul_le_mul (mul_le_mul w1 g3 (by positivity) (by linarith)) g1 g0 (by positivity)
      _ = Real.exp (3 * Λ - 25 / 2 * ℓ) := by
          rw [sub_eq_add_neg, Real.exp_add, show 3 * Λ = Λ + Λ + Λ by ring, Real.exp_add, Real.exp_add, eW]; ring
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  unfold blockF
  linarith

/-- A power of `ℓ` against `exp`: `log` of a multiple of `ℓ ^ a` is small compared with `ℓ`. -/
lemma log_small (C7 C8 a : ℝ) (hC7 : 0 < C7) : ∃ ℓ₀ : ℝ, 1 ≤ ℓ₀ ∧ ∀ ℓ ≥ ℓ₀, C8 * Real.log (C7 * ℓ ^ a) ≤ ℓ / 8 := by
  have h1 : Tendsto (fun ℓ : ℝ => (C8 * Real.log C7) / ℓ + C8 * a * (Real.log ℓ / ℓ)) atTop (𝓝 (0 + C8 * a * 0)) := by
    refine (tendsto_const_nhds.div_atTop tendsto_id).add (Tendsto.const_mul _ ?_)
    have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    simpa using this
  rw [mul_zero, add_zero] at h1
  obtain ⟨ℓ₁, h2⟩ := eventually_atTop.1 (h1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8))
  refine ⟨max 1 ℓ₁, le_max_left _ _, fun ℓ hℓ => ?_⟩
  have hℓ1 : 1 ≤ ℓ := (le_max_left _ _).trans hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have h3 := h2 ℓ ((le_max_right _ _).trans hℓ)
  rw [Real.log_mul hC7.ne' (Real.rpow_pos_of_pos hℓ0 a).ne', Real.log_rpow hℓ0]
  have h4 := mul_le_mul_of_nonneg_right h3 hℓ0.le
  have e : ((C8 * Real.log C7) / ℓ + C8 * a * (Real.log ℓ / ℓ)) * ℓ = C8 * (Real.log C7 + a * Real.log ℓ) := by field_simp
  rw [e] at h4; linarith

lemma four_le_exp : (4 : ℝ) ≤ Real.exp (7 / 4) := by
  have e : Real.exp (7 / 4) = Real.exp (7 / 8) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
  have h2 := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 8)
  rw [e]; nlinarith

set_option maxHeartbeats 1000000 in
/-- **Choice of the parameters.** -/
theorem exists_params {c C h₀ Cm aκ C3 a δ : ℝ} (hc : 0 < c) (hC1 : 1 ≤ C) (hCm : 0 ≤ Cm)
    (haκ : 0 ≤ aκ) (hC3 : 0 ≤ C3) (ha : 1 ≤ a) (hδ : 0 < δ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ CA : ℝ, 1 ≤ CA → ∃ ℓ₀ S₀ : ℝ, 1 ≤ ℓ₀ ∧ 1 ≤ S₀ ∧ ∀ ℓ Sg y : ℝ, ℓ₀ ≤ ℓ → S₀ ≤ Sg → ℓ ≤ 20 * Sg →
      ℓ / 20 ≤ y → 1 ≤ y → y ≤ Sg → y ≤ ℓ ^ a → ∃ (r N D : ℕ) (lam h M : ℝ), 2 ≤ r ∧ 2 * (r : ℝ) ≤ K₀ * Sg ^ (1 - 1 / a) ∧
        0 < lam ∧ lam ≤ 1 ∧ 1 ≤ h ∧ 4 * kR C h₀ * h ^ 3 ≤ M ∧
        N * (N + 1) * (blockF c C h₀ Cm (N * (aκ * Real.exp (-ℓ))) lam h M ((CA * (2 * r)) ^ (CA * (2 * r)))
            (2 ^ D * (Real.exp (C3 * y) * (N + 1))) r * Real.exp (-Sg) +
          (Real.exp (C3 * y) * (N + 1) * (2 * Real.exp (-Sg) / δ) ^ D) ^ 2) ≤ Real.exp (-(10 * ℓ)) * Real.exp (-Sg) ∧
        (Real.exp (C3 * y) * (N + 1) * (1 / 2) ^ N) ^ 2 ≤ Real.exp (-(10 * ℓ)) := by
  have hC0 : 0 < C := by linarith
  have hKR : 1 ≤ kR C h₀ := kR_one C h₀
  have hS0 := kS_nonneg (c := c) (C := C) h₀
  set C5 : ℝ := 2 * C3 + 210 with hC5
  set G : ℝ := C3 + C5 + 2 with hG
  obtain ⟨D, hD⟩ := exists_nat_ge (2 * G + 250)
  set C2 : ℝ := G + D with hC2
  have hC50 : 0 < C5 := by positivity
  have hG0 : 0 < G := by positivity
  have hC20 : 0 < C2 := by positivity
  set K : ℝ := 4 * C2 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨2 * K + 82, by positivity, fun CA hCA => ?_⟩
  set B' : ℝ := 30 * (1 / c) * (C + 1) ^ 2 * (4 * kR C h₀) with hB'
  have hB0 : 0 ≤ B' := by positivity
  -- one constant for all bases
  set C7 : ℝ := (K + 42) + B' + (C5 + 2) * aκ + CA * (2 * (K + 41)) + 2 * (C / c + 1) + 8 * kS c C h₀ * Cm + (1 + 2 * C2) + (C5 + 2) with hC7
  have hCc : 0 < C / c := by positivity
  have g1 : 0 ≤ (C5 + 2) * aκ := by positivity
  have g2 : 0 ≤ CA * (2 * (K + 41)) := by positivity
  have g3 : 0 ≤ 8 * kS c C h₀ * Cm := by positivity
  have hC71 : 1 ≤ C7 := by linarith
  obtain ⟨ℓ₀, hℓ₀, hlog⟩ := log_small C7 (9 + 2 * CA) a (by linarith)
  refine ⟨ℓ₀, max 1 (2 * Real.log (2 / δ)), hℓ₀, le_max_left _ _, fun ℓ Sg y hℓ hSg hℓS hℓy hy1 hyS hya => ?_⟩
  have hℓ1 : 1 ≤ ℓ := hℓ₀.trans hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hy0 : 0 < y := by linarith
  have hSg1 : 1 ≤ Sg := (le_max_left _ _).trans hSg
  set r : ℕ := ⌈K * y / ℓ⌉₊ + 40 with hr
  set N : ℕ := ⌈C5 * y⌉₊ with hN
  set W : ℝ := C7 * y with hWdef
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le hC71 hy1
  have hlogW : (9 + 2 * CA) * Real.log W ≤ ℓ / 8 := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) ?_) (by linarith)) (hlog ℓ hℓ)
    exact mul_le_mul_of_nonneg_left hya (by linarith)
  have hr1 : K * y / ℓ + 40 ≤ r := by rw [hr]; push_cast; linarith [Nat.le_ceil (K * y / ℓ)]
  have hr2 : (r : ℝ) ≤ K * y / ℓ + 41 := by rw [hr]; push_cast; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ K * y / ℓ)]
  have hr3 : (r : ℝ) ≤ (K + 41) * y := by
    have : K * y / ℓ ≤ K * y := div_le_self (by positivity) hℓ1
    linarith
  have hN1 : C5 * y ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) + 1 ≤ (C5 + 2) * y := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ C5 * y)]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hle : ∀ x : ℝ, x ≤ C7 → x * y ≤ W := fun x hx => mul_le_mul_of_nonneg_right hx hy0.le
  have hleC : ∀ x : ℝ, 0 ≤ x → x ≤ C7 → x ≤ W := fun x hx0 hx => (le_mul_of_one_le_right hx0 hy1).trans (hle x hx)
  have w1 : (r : ℝ) + 1 ≤ W := le_trans (by linarith) (hle (K + 42) (by linarith))
  have w2 : B' ≤ W := hleC _ hB0 (by linarith)
  have w3 : N * aκ ≤ W := le_trans (by linarith [mul_le_mul_of_nonneg_right hN2 haκ]) (hle ((C5 + 2) * aκ) (by linarith))
  have w4 : CA * (2 * r) ≤ W := le_trans (by linarith [mul_le_mul_of_nonneg_left hr3 (zero_le_one.trans hCA)]) (hle (CA * (2 * (K + 41))) (by linarith))
  have w5 : 2 * (C / c + 1) ≤ W := hleC _ (by positivity) (by linarith)
  have w6 : 8 * kS c C h₀ * Cm ≤ W := hleC _ g3 (by linarith)
  have w7 : 1 + 2 * C2 * y ≤ W := le_trans (by linarith) (hle (1 + 2 * C2) (by linarith))
  have w8 : (N : ℝ) + 1 ≤ W := hN2.trans (hle _ (by linarith))
  set Λ := Real.log W with hΛ
  have eW : Real.exp Λ = W := Real.exp_log (by linarith)
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg hW
  have hΛ9 : 9 * Λ ≤ ℓ / 8 := by linarith [mul_nonneg (zero_le_one.trans hCA) hΛ0]
  have hNe : (N : ℝ) + 1 ≤ Real.exp ((C5 + 2) * y) := hN2.trans ((by linarith [Real.add_one_le_exp ((C5 + 2) * y)]))
  have hbase : Real.exp (C3 * y) * (N + 1) ≤ Real.exp (G * y) := by
    rw [show G * y = C3 * y + (C5 + 2) * y by rw [hG]; ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left hNe (Real.exp_pos _).le
  have hsc : 2 ^ D * (Real.exp (C3 * y) * (N + 1)) ≤ Real.exp (C2 * y) := by
    rw [show C2 * y = D * y + G * y by rw [hC2]; ring, Real.exp_add]
    refine mul_le_mul ?_ hbase (by positivity) (Real.exp_pos _).le
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by norm_num) ?_ D
    linarith [Real.add_one_le_exp y]
  have hrl : 4 * (C2 * y) + 40 * ℓ ≤ r * ℓ := by
    have h1 := mul_le_mul_of_nonneg_right hr1 hℓ0.le
    have h2 : (K * y / ℓ + 40) * ℓ = K * y + 40 * ℓ := by field_simp
    rw [h2] at h1; rw [hK] at h1; linarith
  have hF := blockF_le hc hC1 hCm hCA haκ hB' hW (by omega : 1 ≤ r) w1 w2 w3 w4 w5 w6 w7 hℓ0.le (by positivity)
    (by positivity : 0 ≤ 2 ^ D * (Real.exp (C3 * y) * (N + 1))) hsc hlogW hrl
  have hNN : (N : ℝ) * (N + 1) ≤ Real.exp (ℓ / 4) := by
    calc _ ≤ W * W := mul_le_mul (by linarith) w8 (by positivity) (by linarith)
      _ = Real.exp (Λ + Λ) := by rw [Real.exp_add, eW]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h4 : (4 : ℝ) ≤ Real.exp (7 / 4 * ℓ) := by
    exact four_le_exp.trans (Real.exp_le_exp.2 (by linarith))
  refine ⟨r, N, D, Real.exp (-(ℓ / 2)), Real.exp (ℓ / 24), 4 * kR C h₀ * Real.exp (ℓ / 24) ^ 3, by omega, ?_, Real.exp_pos _,
    Real.exp_le_one_iff.2 (by linarith), Real.one_le_exp (by positivity), le_rfl, ?_, ?_⟩
  · -- the order
    have ha0 : 0 < a := by linarith
    have hyl : y ^ (1 / a) ≤ ℓ := by
      calc _ ≤ (ℓ ^ a) ^ (1 / a) := Real.rpow_le_rpow hy0.le hya (by positivity)
        _ = ℓ := by rw [← Real.rpow_mul hℓ0.le, mul_one_div_cancel ha0.ne', Real.rpow_one]
    have h1a : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one ha0]; exact ha
    have h5 : y / ℓ ≤ Sg ^ (1 - 1 / a) := by
      calc y / ℓ ≤ y / y ^ (1 / a) := div_le_div_of_nonneg_left hy0.le (Real.rpow_pos_of_pos hy0 _) hyl
        _ = y ^ (1 - 1 / a) := by rw [Real.rpow_sub hy0, Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow hy0.le hyS h1a
    have h6 : 1 ≤ Sg ^ (1 - 1 / a) := Real.one_le_rpow hSg1 h1a
    have h7 : K * y / ℓ ≤ K * Sg ^ (1 - 1 / a) := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h5 hK0.le
    linarith
  · have e0 := Real.exp_pos (-Sg)
    have s1 : N * (N + 1) * blockF c C h₀ Cm (N * (aκ * Real.exp (-ℓ))) (Real.exp (-(ℓ / 2))) (Real.exp (ℓ / 24))
        (4 * kR C h₀ * Real.exp (ℓ / 24) ^ 3) ((CA * (2 * r)) ^ (CA * (2 * r))) (2 ^ D * (Real.exp (C3 * y) * (N + 1))) r ≤
        1 / 2 * Real.exp (-(10 * ℓ)) := by
      calc _ ≤ N * (N + 1) * (2 * Real.exp (-(12 * ℓ))) := mul_le_mul_of_nonneg_left hF (by positivity)
        _ ≤ Real.exp (ℓ / 4) * (2 * Real.exp (-(12 * ℓ))) := mul_le_mul_of_nonneg_right hNN (by positivity)
        _ = 1 / 2 * (4 * Real.exp (ℓ / 4 - 12 * ℓ)) := by rw [sub_eq_add_neg, Real.exp_add]; ring
        _ ≤ 1 / 2 * (Real.exp (7 / 4 * ℓ) * Real.exp (ℓ / 4 - 12 * ℓ)) := by gcongr
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    have s2 : N * (N + 1) * (Real.exp (C3 * y) * (N + 1) * (2 * Real.exp (-Sg) / δ) ^ D) ^ 2 ≤
        1 / 2 * Real.exp (-(10 * ℓ)) * Real.exp (-Sg) := by
      have v1 : 2 * Real.exp (-Sg) / δ ≤ Real.exp (-(Sg / 2)) := by
        have v2 : 2 / δ ≤ Real.exp (Sg / 2) := by
          have v3 : Real.log (2 / δ) ≤ Sg / 2 := by linarith [(le_max_right 1 (2 * Real.log (2 / δ))).trans hSg]
          rw [← Real.exp_log (by positivity : 0 < 2 / δ)]; exact Real.exp_le_exp.2 v3
        calc _ = 2 / δ * Real.exp (-Sg) := by ring
          _ ≤ Real.exp (Sg / 2) * Real.exp (-Sg) := mul_le_mul_of_nonneg_right v2 e0.le
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
      have v4 : (2 * Real.exp (-Sg) / δ) ^ D ≤ Real.exp (-(D * (Sg / 2))) := by
        refine (pow_le_pow_left₀ (by positivity) v1 D).trans (le_of_eq ?_)
        rw [← Real.exp_nat_mul]; congr 1; ring
      have v5 : Real.exp (C3 * y) * (N + 1) * (2 * Real.exp (-Sg) / δ) ^ D ≤ Real.exp (G * Sg - D * (Sg / 2)) := by
        rw [sub_eq_add_neg, Real.exp_add]
        refine mul_le_mul (hbase.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hyS hG0.le))) v4 (by positivity) (Real.exp_pos _).le
      calc _ ≤ Real.exp (ℓ / 4) * Real.exp (G * Sg - D * (Sg / 2)) ^ 2 :=
            mul_le_mul hNN (pow_le_pow_left₀ (by positivity) v5 2) (by positivity) (Real.exp_pos _).le
        _ = 1 / 4 * (4 * Real.exp (ℓ / 4 + 2 * (G * Sg - D * (Sg / 2)))) := by
            rw [← Real.exp_nat_mul, Real.exp_add]; push_cast; ring
        _ ≤ 1 / 4 * (Real.exp (7 / 4 * ℓ) * Real.exp (ℓ / 4 + 2 * (G * Sg - D * (Sg / 2)))) := by gcongr
        _ = 1 / 4 * Real.exp (7 / 4 * ℓ + (ℓ / 4 + 2 * (G * Sg - D * (Sg / 2)))) := by rw [Real.exp_add (7 / 4 * ℓ)]
        _ ≤ 1 / 4 * Real.exp (-(10 * ℓ) + -Sg) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
            have h1 := mul_le_mul_of_nonneg_right hD (by linarith : 0 ≤ Sg)
            linarith
        _ ≤ _ := by rw [Real.exp_add]; linarith [mul_pos (Real.exp_pos (-(10 * ℓ))) e0]
    calc _ = N * (N + 1) * blockF c C h₀ Cm (N * (aκ * Real.exp (-ℓ))) (Real.exp (-(ℓ / 2))) (Real.exp (ℓ / 24))
            (4 * kR C h₀ * Real.exp (ℓ / 24) ^ 3) ((CA * (2 * r)) ^ (CA * (2 * r))) (2 ^ D * (Real.exp (C3 * y) * (N + 1))) r * Real.exp (-Sg) +
            N * (N + 1) * (Real.exp (C3 * y) * (N + 1) * (2 * Real.exp (-Sg) / δ) ^ D) ^ 2 := by ring
      _ ≤ 1 / 2 * Real.exp (-(10 * ℓ)) * Real.exp (-Sg) + 1 / 2 * Real.exp (-(10 * ℓ)) * Real.exp (-Sg) :=
          add_le_add (mul_le_mul_of_nonneg_right s1 e0.le) s2
      _ = _ := by ring
  · have u1 : ((1 : ℝ) / 2) ^ N ≤ Real.exp (-(N / 2)) := by
      have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2)) := by have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
      refine (pow_le_pow_left₀ (by norm_num) h1 N).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul]; congr 1; ring
    have u2 : Real.exp (C3 * y) * (N + 1) * (1 / 2) ^ N ≤ Real.exp (C3 * y + Λ + -(N / 2)) := by
      rw [Real.exp_add, Real.exp_add, eW]
      exact mul_le_mul (mul_le_mul_of_nonneg_left w8 (Real.exp_pos _).le) u1 (by positivity) (by positivity)
    refine (pow_le_pow_left₀ (by positivity) u2 2).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    rw [hC5] at hN1
    linarith

end

end Anderson3D.Msd
