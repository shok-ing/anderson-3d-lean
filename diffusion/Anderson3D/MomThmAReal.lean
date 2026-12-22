import Anderson3D.MomThmARec

/-!
# Step 18: inequalities between real numbers

Moment proof, step 18. The real-number part of the recursion and of the choice of the threshold `S₀`; no run here.

* `ev_poly_exp`: `C S ^ n exp (-a S) ≤ 1` for all large `S`.
* `gamma_le`: the factor in front of the previous moment in one group is at most `β ^ p / 2`, where `β ^ 8 = t_{n'} / t_n`.
* `bg_le`, `final_le`: the constants.
* `x_le`, `start_of`, `num_of`: the three conditions on `S` which are not of the form of `ev_poly_exp`.
-/

namespace Anderson3D.MomRun.ThmA

open Filter Topology

/-- **A power times a decaying exponential is eventually at most one.** -/
lemma ev_poly_exp (C a : ℝ) (n : ℕ) (ha : 0 < a) : ∀ᶠ S in atTop, C * S ^ n * Real.exp (-(a * S)) ≤ 1 := by
  have h1 : Tendsto (fun S : ℝ => (a * S) ^ n * Real.exp (-(a * S))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop ha)
  have h2 : Tendsto (fun S : ℝ => C * (a ^ n)⁻¹ * ((a * S) ^ n * Real.exp (-(a * S)))) atTop (𝓝 0) := by
    have := h1.const_mul (C * (a ^ n)⁻¹)
    rwa [mul_zero] at this
  refine (h2.eventually_lt_const one_pos).mono fun S hS => ?_
  have ha' : a ^ n ≠ 0 := pow_ne_zero _ ha.ne'
  have e : C * S ^ n * Real.exp (-(a * S)) = C * (a ^ n)⁻¹ * ((a * S) ^ n * Real.exp (-(a * S))) := by
    rw [mul_pow]; field_simp
  rw [e]; exact hS.le

/-- **The factor of one group.** With `α = β ^ 8 ≤ 1`, `p = 2 h ≥ 4`, `A₀ K p (μ + 1) ^ 2 β ≤ 1 / 4` and `ε ≤ 1 / 4`. -/
lemma gamma_le {A₀ Kf β ε : ℝ} {p h μ : ℕ} (hA : 0 ≤ A₀) (hK : 0 ≤ Kf) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hε : ε ≤ 1 / 4) (hph : p = 2 * h) (hp : 4 ≤ p)
    (hx : A₀ * Kf * p * ((μ : ℝ) + 1) ^ 2 * β ≤ 1 / 4) :
    A₀ ^ p * Kf ^ p * (p : ℝ) ^ p * ((μ : ℝ) + 1) ^ (p + 1) * ((β ^ 8)⁻¹ * (β ^ 8) ^ h) + ε * (β ^ 8) ^ h ≤
      β ^ p / 2 := by
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
  have hb8 : β ^ 8 ≠ 0 := pow_ne_zero _ hβ0.ne'
  have e1 : (β ^ 8)⁻¹ * (β ^ 8) ^ (g + 1) = β ^ (8 * g) := by
    rw [pow_succ (β ^ 8) g, mul_comm ((β ^ 8)⁻¹), mul_inv_cancel_right₀ hb8, ← pow_mul]
  have e2 : (β ^ 8) ^ (g + 1) = β ^ (8 * (g + 1)) := by rw [← pow_mul]
  rw [e1, e2]
  set M : ℝ := (μ : ℝ) + 1 with hM_def
  have hM : 1 ≤ M := by rw [hM_def]; have := Nat.cast_nonneg (α := ℝ) μ; linarith
  have hpR : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  set y := A₀ * Kf * p * M * β with hy_def
  have hy : 0 ≤ y := by positivity
  have hyM : y * M ≤ 1 / 4 := by
    have : y * M = A₀ * Kf * p * M ^ 2 * β := by rw [hy_def]; ring
    linarith
  have hyM0 : 0 ≤ y * M := by positivity
  have hxp : (y * M) ^ p ≤ 1 / 4 := (pow_le_of_le_one hyM0 (by linarith) (by omega)).trans hyM
  have hMp : M ≤ M ^ p := le_self_pow₀ hM (by omega)
  have hyp : y ^ p * M ≤ 1 / 4 := by
    have : y ^ p * M ≤ y ^ p * M ^ p := mul_le_mul_of_nonneg_left hMp (pow_nonneg hy p)
    rw [← mul_pow] at this
    linarith
  have hβp : 0 ≤ β ^ p := pow_nonneg hβ0.le p
  have t1 : β ^ (8 * g) ≤ β ^ (2 * p) := pow_le_pow_of_le_one hβ0.le hβ1 (by omega)
  have t2 : β ^ (8 * (g + 1)) ≤ β ^ p := pow_le_pow_of_le_one hβ0.le hβ1 (by omega)
  have hc : 0 ≤ A₀ ^ p * Kf ^ p * (p : ℝ) ^ p * M ^ (p + 1) := by positivity
  have T1 : A₀ ^ p * Kf ^ p * (p : ℝ) ^ p * M ^ (p + 1) * β ^ (8 * g) ≤ β ^ p / 4 := by
    calc A₀ ^ p * Kf ^ p * (p : ℝ) ^ p * M ^ (p + 1) * β ^ (8 * g)
        ≤ A₀ ^ p * Kf ^ p * (p : ℝ) ^ p * M ^ (p + 1) * β ^ (2 * p) := mul_le_mul_of_nonneg_left t1 hc
      _ = (y ^ p * M) * β ^ p := by rw [hy_def]; ring
      _ ≤ (1 / 4) * β ^ p := mul_le_mul_of_nonneg_right hyp hβp
      _ = β ^ p / 4 := by ring
  have T2 : ε * β ^ (8 * (g + 1)) ≤ β ^ p / 4 := by
    calc ε * β ^ (8 * (g + 1)) ≤ (1 / 4) * β ^ p := mul_le_mul hε t2 (pow_nonneg hβ0.le _) (by norm_num)
      _ = β ^ p / 4 := by ring
  linarith

/-- **The constant term of one group.** -/
lemma bg_le {A₀ Kf Ks t0 σ ε : ℝ} {p h : ℕ} (hA : 1 ≤ A₀) (hK : 1 ≤ Kf) (hσ : 0 < σ) (ht0 : σ ^ 2 ≤ t0)
    (hε : ε ≤ 1) (hhp : h ≤ p) (hp : 1 ≤ p) :
    A₀ ^ p * Kf ^ p * (1 + (p : ℝ) ^ p * (2 / t0) ^ h) + ε ≤ 3 * (A₀ * Kf * max 1 Ks * (1 + 2 / σ ^ 2) * p) ^ p := by
  set D := 1 + 2 / σ ^ 2 with hD_def
  have hσ2 : 0 < σ ^ 2 := by positivity
  have ht0p : 0 < t0 := hσ2.trans_le ht0
  have hD : 1 ≤ D := by have : 0 ≤ 2 / σ ^ 2 := by positivity
                        linarith
  have h2 : 2 / t0 ≤ D := by
    have : 2 / t0 ≤ 2 / σ ^ 2 := div_le_div_of_nonneg_left (by norm_num) hσ2 ht0
    linarith
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hMx : 1 ≤ max 1 Ks := le_max_left _ _
  have hAK : 1 ≤ A₀ * Kf := one_le_mul_of_one_le_of_one_le hA hK
  set C := A₀ * Kf * max 1 Ks * D * p with hC_def
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hAK hMx) hD) hpR
  have hCp : 1 ≤ C ^ p := one_le_pow₀ hC
  have h3 : (2 / t0) ^ h ≤ D ^ p := (pow_le_pow_left₀ (by positivity) h2 h).trans (pow_le_pow_right₀ hD hhp)
  have h4 : A₀ ^ p * Kf ^ p ≤ C ^ p := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ p
    have : 1 ≤ max 1 Ks * D * p := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hMx hD) hpR
    calc A₀ * Kf = A₀ * Kf * 1 := (mul_one _).symm
      _ ≤ A₀ * Kf * (max 1 Ks * D * p) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = C := by rw [hC_def]; ring
  have h5 : A₀ ^ p * Kf ^ p * ((p : ℝ) ^ p * (2 / t0) ^ h) ≤ C ^ p := by
    calc A₀ ^ p * Kf ^ p * ((p : ℝ) ^ p * (2 / t0) ^ h) ≤ A₀ ^ p * Kf ^ p * ((p : ℝ) ^ p * D ^ p) := by
          have : 0 ≤ A₀ ^ p * Kf ^ p := by positivity
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) this
      _ = (A₀ * Kf * D * p) ^ p := by ring
      _ ≤ C ^ p := by
          refine pow_le_pow_left₀ (by positivity) ?_ p
          have : A₀ * Kf * D * p * 1 ≤ A₀ * Kf * D * p * max 1 Ks := mul_le_mul_of_nonneg_left hMx (by positivity)
          rw [hC_def]; linarith
  nlinarith

/-- **The final constant.** -/
lemma final_le {C1 C3 : ℝ} (h1 : 1 ≤ C1) (h3 : 0 ≤ C3) {p : ℕ} (hp : 1 ≤ p) :
    8 * (C1 * p) ^ p + (C3 * p) ^ p ≤ (9 * max C1 C3 * p) ^ (9 * max C1 C3 * p : ℝ) := by
  set M := max C1 C3 with hM_def
  have hM1 : 1 ≤ M := h1.trans (le_max_left _ _)
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) ≤ p := by linarith
  have a1 : (C1 * p) ^ p ≤ (M * p) ^ p := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (le_max_left _ _) hp0) p
  have a2 : (C3 * p) ^ p ≤ (M * p) ^ p := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (le_max_right _ _) hp0) p
  have a3 : (9 : ℝ) ≤ 9 ^ p := le_self_pow₀ (by norm_num) (by omega)
  have hMp : 0 ≤ (M * p) ^ p := by positivity
  have hbase : 1 ≤ 9 * M * p := by nlinarith
  have hexp : (p : ℝ) ≤ 9 * M * p := by nlinarith
  calc 8 * (C1 * p) ^ p + (C3 * p) ^ p ≤ 9 * (M * p) ^ p := by linarith
    _ ≤ 9 ^ p * (M * p) ^ p := mul_le_mul_of_nonneg_right a3 hMp
    _ = (9 * M * p) ^ p := by ring
    _ = (9 * M * p) ^ (p : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (9 * M * p) ^ (9 * M * p : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase hexp

/-- **The condition on the leading factor**: `a p M ^ 2 β ≤ 1 / 4`, from `β ^ 8 (p S) ^ 40 < 4 / 3`, `M ≤ 33 S` and `S` large. -/
lemma x_le {a P M β S : ℝ} (ha : 0 ≤ a) (hP : 1 ≤ P) (hM0 : 0 ≤ M) (hM : M ≤ 33 * S) (hS : 1 ≤ S) (hβ0 : 0 ≤ β)
    (hβ : β ^ 8 * (P * S) ^ 40 ≤ 4 / 3) (hW : 4 ^ 8 * 1089 ^ 8 * (4 / 3) * a ^ 8 + 1 ≤ S) :
    a * P * M ^ 2 * β ≤ 1 / 4 := by
  set u := P * S with hu_def
  have hu1 : 1 ≤ u := one_le_mul_of_one_le_of_one_le hP hS
  have hPu : P ≤ u := by rw [hu_def]; nlinarith
  have hSu : S ≤ u := by rw [hu_def]; nlinarith
  have hMu : M ≤ 33 * u := hM.trans (by linarith)
  set y := 1089 * a * u ^ 3 * β with hy_def
  have hy0 : 0 ≤ y := by positivity
  have hxy : a * P * M ^ 2 * β ≤ y := by
    have hM2 : M ^ 2 ≤ (33 * u) ^ 2 := pow_le_pow_left₀ hM0 hMu 2
    calc a * P * M ^ 2 * β ≤ a * u * (33 * u) ^ 2 * β := by
          have h1 : a * P ≤ a * u := mul_le_mul_of_nonneg_left hPu ha
          have h2 : a * P * M ^ 2 ≤ a * u * (33 * u) ^ 2 := mul_le_mul h1 hM2 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right h2 hβ0
      _ = y := by rw [hy_def]; ring
  have hx0 : 0 ≤ a * P * M ^ 2 * β := by positivity
  refine le_trans hxy ?_
  set W := 4 ^ 8 * 1089 ^ 8 * (4 / 3) * a ^ 8 + 1 with hW_def
  have hW0 : 0 < W := by positivity
  have hu16 : u ≤ u ^ 16 := le_self_pow₀ hu1 (by norm_num)
  have hWu : W ≤ u ^ 16 := hW.trans (hSu.trans hu16)
  have hy8 : y ^ 8 * u ^ 16 ≤ 1089 ^ 8 * a ^ 8 * (4 / 3) := by
    have e : y ^ 8 * u ^ 16 = 1089 ^ 8 * a ^ 8 * (β ^ 8 * u ^ 40) := by rw [hy_def]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hβ (by positivity)
  have hy8' : y ^ 8 * W ≤ W / 4 ^ 8 := by
    calc y ^ 8 * W ≤ y ^ 8 * u ^ 16 := mul_le_mul_of_nonneg_left hWu (by positivity)
      _ ≤ 1089 ^ 8 * a ^ 8 * (4 / 3) := hy8
      _ ≤ W / 4 ^ 8 := by rw [hW_def]; ring_nf; nlinarith [pow_nonneg ha 8]
  have hy8'' : y ^ 8 ≤ (1 / 4) ^ 8 := by
    have : y ^ 8 * W ≤ (1 / 4) ^ 8 * W := by rw [show (1 / 4 : ℝ) ^ 8 * W = W / 4 ^ 8 by ring]; exact hy8'
    exact le_of_mul_le_mul_right this hW0
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hy8''

/-- **The start is forgotten**: `e ^ (-S) ≤ w ^ 41` from `w V ≥ c e ^ (-S / 100)` with `V = (K S ^ 2) ^ 40` and `S` large. -/
lemma start_of {w c K S : ℝ} (hc : 0 < c) (hK : 0 < K) (hS : 0 < S)
    (hw : c * Real.exp (-(1 / 100 * S)) ≤ w * (K * S ^ 2) ^ 40)
    (hev : K ^ 1640 / c ^ 41 * S ^ 3280 * Real.exp (-(59 / 100 * S)) ≤ 1) :
    Real.exp (-S) ≤ w ^ 41 := by
  set V := (K * S ^ 2) ^ 40 with hV
  have hV0 : 0 < V := by positivity
  have h1 : (c * Real.exp (-(1 / 100 * S))) ^ 41 ≤ (w * V) ^ 41 := pow_le_pow_left₀ (by positivity) hw 41
  have h2 : K ^ 1640 * S ^ 3280 * Real.exp (-(59 / 100 * S)) ≤ c ^ 41 := by
    have hc41 : 0 < c ^ 41 := by positivity
    have := mul_le_mul_of_nonneg_left hev hc41.le
    rw [show c ^ 41 * (K ^ 1640 / c ^ 41 * S ^ 3280 * Real.exp (-(59 / 100 * S))) =
      K ^ 1640 * S ^ 3280 * Real.exp (-(59 / 100 * S)) by field_simp] at this
    linarith
  have e1 : (c * Real.exp (-(1 / 100 * S))) ^ 41 = c ^ 41 * Real.exp (-(41 / 100 * S)) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have e2 : V ^ 41 = K ^ 1640 * S ^ 3280 := by rw [hV, ← pow_mul, mul_pow, ← pow_mul]
  have e3 : Real.exp (-S) = Real.exp (-(41 / 100 * S)) * Real.exp (-(59 / 100 * S)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-S) * V ^ 41 ≤ w ^ 41 * V ^ 41 := by
    rw [e2, e3]
    have hE : 0 < Real.exp (-(41 / 100 * S)) := Real.exp_pos _
    calc Real.exp (-(41 / 100 * S)) * Real.exp (-(59 / 100 * S)) * (K ^ 1640 * S ^ 3280)
        = Real.exp (-(41 / 100 * S)) * (K ^ 1640 * S ^ 3280 * Real.exp (-(59 / 100 * S))) := by ring
      _ ≤ Real.exp (-(41 / 100 * S)) * c ^ 41 := mul_le_mul_of_nonneg_left h2 hE.le
      _ = (c * Real.exp (-(1 / 100 * S))) ^ 41 := by rw [e1]; ring
      _ ≤ (w * V) ^ 41 := h1
      _ = w ^ 41 * (K ^ 1640 * S ^ 3280) := by rw [mul_pow, e2]
  exact le_of_mul_le_mul_right h3 (by positivity)

/-- **Inner failures are negligible**: `m N C₀ e ^ (5 p S) exp (-c T) ≤ 1` from `m ℓ ≤ S`, `N ≤ 64 e ^ (60 S)`, `p ≤ K S`,
`T ≥ e ^ (γ S / 100)` and `S` large. -/
lemma num_of {m N C0 ℓ K cf γ T S : ℝ} {p : ℕ} (hℓ : 0 < ℓ) (hm : m * ℓ ≤ S) (hN0 : 0 ≤ N)
    (hN : N ≤ 64 * Real.exp (60 * S)) (hC0 : 0 < C0) (hp : (p : ℝ) ≤ K * S) (hcf : 0 < cf) (hγ : 0 < γ)
    (hS : 1 ≤ S) (hT : Real.exp (γ * S / 100) ≤ T)
    (hev : (61 + 5 * K + |Real.log (64 * C0 / ℓ)|) / (cf * γ ^ 3 / (6 * 10 ^ 6)) ≤ S) :
    m * N * C0 * Real.exp S ^ (5 * p) * Real.exp (-cf * T) ≤ 1 := by
  set c2 := cf * γ ^ 3 / (6 * 10 ^ 6) with hc2
  have hc2p : 0 < c2 := by positivity
  set Λ := Real.log (64 * C0 / ℓ) with hΛ
  have hS0 : 0 ≤ S := by linarith
  -- the exponential of the cube
  have hT3 : c2 * S ^ 3 ≤ cf * T := by
    have hx : 0 ≤ γ * S / 100 := by positivity
    have h1 := Real.pow_div_factorial_le_exp _ hx 3
    have h2 : (γ * S / 100) ^ 3 / (Nat.factorial 3 : ℝ) = γ ^ 3 * S ^ 3 / (6 * 10 ^ 6) := by
      rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]]; ring
    rw [h2] at h1
    have h3 : γ ^ 3 * S ^ 3 / (6 * 10 ^ 6) ≤ T := h1.trans hT
    have := mul_le_mul_of_nonneg_left h3 hcf.le
    rw [hc2]; nlinarith
  have hE1 : Real.exp (-cf * T) ≤ Real.exp (-(c2 * S ^ 3)) := Real.exp_le_exp.2 (by linarith)
  have hE2 : Real.exp S ^ (5 * p) ≤ Real.exp (5 * K * S ^ 2) := by
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_; push_cast; nlinarith
  have hm' : m ≤ S / ℓ := by rw [le_div_iff₀ hℓ]; exact hm
  have hSe : S ≤ Real.exp S := by have := Real.add_one_le_exp S; linarith
  have hmS : m ≤ Real.exp S / ℓ := hm'.trans (div_le_div_of_nonneg_right hSe hℓ.le)
  -- the polynomial comparison
  have hpoly : Λ + 61 * S + 5 * K * S ^ 2 ≤ c2 * S ^ 3 := by
    have h1 : (61 + 5 * K + |Λ|) ≤ c2 * S := by rw [div_le_iff₀ hc2p] at hev; linarith
    have hS2 : S ≤ S ^ 2 := by nlinarith
    have hS3 : S ^ 2 ≤ S ^ 3 := by nlinarith
    have h2 : (61 + 5 * K + |Λ|) * S ^ 2 ≤ c2 * S * S ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
    have hΛ' : Λ ≤ |Λ| := le_abs_self Λ
    have h3 : |Λ| ≤ |Λ| * S ^ 2 := by nlinarith [abs_nonneg Λ]
    nlinarith
  have hfin : 64 * C0 / ℓ * Real.exp (61 * S + 5 * K * S ^ 2 - c2 * S ^ 3) ≤ 1 := by
    have h64 : 0 < 64 * C0 / ℓ := by positivity
    rw [← Real.exp_log h64, ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by rw [← hΛ]; linarith)
  have he0 : 0 ≤ Real.exp S ^ (5 * p) := by positivity
  calc m * N * C0 * Real.exp S ^ (5 * p) * Real.exp (-cf * T)
      ≤ (Real.exp S / ℓ) * (64 * Real.exp (60 * S)) * C0 * Real.exp (5 * K * S ^ 2) * Real.exp (-(c2 * S ^ 3)) := by
        gcongr
    _ = 64 * C0 / ℓ * Real.exp (61 * S + 5 * K * S ^ 2 - c2 * S ^ 3) := by
        rw [show 61 * S + 5 * K * S ^ 2 - c2 * S ^ 3 = S + 60 * S + 5 * K * S ^ 2 + -(c2 * S ^ 3) by ring,
          Real.exp_add, Real.exp_add, Real.exp_add]
        ring
    _ ≤ 1 := hfin

end Anderson3D.MomRun.ThmA
