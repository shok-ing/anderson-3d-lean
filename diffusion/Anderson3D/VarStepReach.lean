import Anderson3D.VarStepBaire
import Anderson3D.StageState

/-!
# Final clocks of the horizons with steps near one value

`clockM σ q m m = σ² q^m / (1 - q^m)` is the final clock of the horizon with constant step `q` and `m` stages.

* `exists_exact`: every small `s` is the final clock for some `m` and some `q` arbitrarily close to `q*`.
* `exists_reach`: if the good steps are non-meagre in every open part of `(a, b)`, there is one sequence of good
  steps `q_n → q*` and stage numbers `m_n → ∞` whose final clocks reach every small `s` up to a factor tending
  to one.
-/

namespace Anderson3D.VarStep

open Set Filter Topology AndersonTools

/-- Every small `s` is a final clock with step near `q*`. -/
theorem exists_exact {qs σ : ℝ} (h0 : 0 < qs) (h1 : qs < 1) (hσ : 0 < σ) {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ → ∃ M : ℕ, ∃ q : ℝ, K ≤ M ∧ 0 < M ∧ 0 < q ∧ q < 1 ∧ |q - qs| < ε ∧
      Replay.clockM σ q M M = s := by
  set r := -Real.log qs with hr
  have hr0 : 0 < r := neg_pos.2 (Real.log_neg h0 h1)
  set A : ℝ := max (K : ℝ) (r / ε) + 1 with hA
  have hA0 : 0 < A := by have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
                         have := this.trans (le_max_left (K : ℝ) (r / ε)); linarith
  refine ⟨σ ^ 2 * Real.exp (-(r * A)), by positivity, fun s hs hs1 => ?_⟩
  set v := Real.log ((σ ^ 2 + s) / s) with hv
  have hv1 : r * A ≤ v := by
    rw [hv, Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hs]
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)] at hs1
    linarith
  have hv0 : 0 < v := (mul_pos hr0 hA0).trans_le hv1
  set M := ⌈v / r⌉₊ with hM
  have hM1 : v / r ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) < v / r + 1 := Nat.ceil_lt_add_one (div_nonneg hv0.le hr0.le)
  have hAM : A ≤ M := le_trans (by rw [le_div_iff₀ hr0]; linarith) hM1
  have hMr : (0 : ℝ) < M := hA0.trans_le hAM
  have hM0 : 0 < M := by exact_mod_cast hMr
  rw [div_le_iff₀ hr0] at hM1
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hr0] at hM2
  have e1 : v / M ≤ r := by rw [div_le_iff₀ hMr]; linarith
  have e2 : r - v / M < ε := by
    have h2 : r / ε < M := by linarith [le_max_right (K : ℝ) (r / ε)]
    rw [div_lt_iff₀ hε] at h2
    have h3 : (r - v / M) * M < ε * M := by rw [sub_mul, div_mul_cancel₀ _ hMr.ne']; linarith
    exact lt_of_mul_lt_mul_right h3 hMr.le
  have hqs : qs = Real.exp (-r) := by rw [hr, neg_neg, Real.exp_log h0]
  have hpow : Real.exp (-(v / M)) ^ M = s / (σ ^ 2 + s) := by
    rw [← Real.exp_nat_mul, mul_neg, mul_div_cancel₀ _ hMr.ne', Real.exp_neg, hv, Real.exp_log (by positivity),
      inv_div]
  refine ⟨M, Real.exp (-(v / M)), ?_, hM0, Real.exp_pos _, ?_, ?_, ?_⟩
  · have : (K : ℝ) ≤ M := by linarith [le_max_left (K : ℝ) (r / ε)]
    exact_mod_cast this
  · rw [Real.exp_lt_one_iff]; exact neg_lt_zero.2 (div_pos hv0 hMr)
  · have h3 : Real.exp (-r) ≤ Real.exp (-(v / M)) := Real.exp_le_exp.2 (by linarith)
    rw [hqs, abs_of_nonneg (sub_nonneg.2 h3)]
    have h4 : Real.exp (-r) = Real.exp (-(v / M)) * Real.exp (-(r - v / M)) := by rw [← Real.exp_add]; congr 1; ring
    have h5 : 1 - (r - v / M) ≤ Real.exp (-(r - v / M)) := by linarith [Real.add_one_le_exp (-(r - v / M))]
    have h6 : Real.exp (-(v / M)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg hv0.le hMr.le))
    have h7 := Real.exp_pos (-(v / M))
    nlinarith
  · unfold Replay.clockM Replay.lambdaSq
    rw [hpow]
    have h8 : 1 - s / (σ ^ 2 + s) = σ ^ 2 / (σ ^ 2 + s) := by field_simp; ring
    rw [h8]; field_simp

/-- One good step for one target. -/
lemma exists_good_near {Q : Set ℝ} {a b : ℝ} (hQ : Fat Q (Ioo a b)) {qs σ : ℝ} (hqs : qs ∈ Ioo a b) (h0 : 0 < qs)
    (h1 : qs < 1) (hσ : 0 < σ) {M : Set ℝ} (hM : M.Countable) {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ → ∃ m : ℕ, ∃ q : ℝ, K ≤ m ∧ 0 < m ∧ q ∈ Q ∧ q ∈ Ioo a b ∧ q ∉ M ∧
      0 < q ∧ q < 1 ∧ |q - qs| < ε ∧ |Replay.clockM σ q m m / s - 1| < ε := by
  set e := min (ε / 2) (min (qs - a) (b - qs)) with he
  have he0 : 0 < e := lt_min (by linarith) (lt_min (sub_pos.2 hqs.1) (sub_pos.2 hqs.2))
  obtain ⟨s₀, hs₀, H⟩ := exists_exact h0 h1 hσ he0 K
  refine ⟨s₀, hs₀, fun s hs hs1 => ?_⟩
  obtain ⟨m, p, k1, k2, k3, k4, k5, k6⟩ := H s hs hs1
  have hc : ContinuousAt (fun q : ℝ => Replay.clockM σ q m m / s) p := by
    unfold Replay.clockM Replay.lambdaSq
    have h2 : 1 - p ^ m ≠ 0 := (sub_pos.2 (pow_lt_one₀ k3.le k4 k2.ne')).ne'
    fun_prop (disch := assumption)
  obtain ⟨d, hd, Hd⟩ := Metric.continuousAt_iff.1 hc ε hε
  rw [abs_lt] at k5
  have hp : p ∈ Ioo a b := by
    have h3 := (min_le_right (ε / 2) (min (qs - a) (b - qs))).trans (min_le_left _ _)
    have h4 := (min_le_right (ε / 2) (min (qs - a) (b - qs))).trans (min_le_right _ _)
    constructor <;> linarith
  obtain ⟨q, g1, g2, g3, g4⟩ := hQ.exists_near isOpen_Ioo hp
    (lt_min (half_pos hε) (lt_min hd (lt_min k3 (sub_pos.2 k4)))) hM
  have g5 := g4.trans_le (min_le_left _ _)
  have g6 := g4.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have g7 := g4.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have g8 := g4.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [abs_lt] at g5 g7 g8
  refine ⟨m, q, k1, k2, g1, g2, g3, by linarith, by linarith, ?_, ?_⟩
  · have := min_le_left (ε / 2) (min (qs - a) (b - qs))
    rw [abs_lt]; constructor <;> linarith
  · have h5 := Hd (x := q) (by rwa [Real.dist_eq])
    rw [k6, div_self hs.ne', Real.dist_eq] at h5
    exact h5

/-- **One sequence of horizons for all small dampings.** -/
theorem exists_reach {Q : Set ℝ} {a b : ℝ} (hQ : Fat Q (Ioo a b)) {qs σ : ℝ} (hqs : qs ∈ Ioo a b) (h0 : 0 < qs)
    (h1 : qs < 1) (hσ : 0 < σ) {M : Set ℝ} (hM : M.Countable) :
    ∃ (q : ℕ → ℝ) (m : ℕ → ℕ),
      (∀ n, q n ∈ Q ∧ q n ∈ Ioo a b ∧ q n ∉ M ∧ 0 < q n ∧ q n < 1 ∧ 0 < m n ∧
        q n ^ m n ≤ min (3 / 4) (σ ^ 2)) ∧
      Tendsto q atTop (𝓝 qs) ∧ Tendsto m atTop atTop ∧
      Tendsto (fun n => Replay.clockM σ (q n) (m n) (m n)) atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ n, |Replay.clockM σ (q n) (m n) (m n) / s - 1| ≤ ε := by
  classical
  -- thresholds for the precision `1 / (j + 1)`
  have key : ∀ j : ℕ, ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ → ∃ m : ℕ, ∃ q : ℝ, j ≤ m ∧ 0 < m ∧ q ∈ Q ∧
      q ∈ Ioo a b ∧ q ∉ M ∧ 0 < q ∧ q < 1 ∧ |q - qs| < 1 / ((j : ℝ) + 1) ∧
      |Replay.clockM σ q m m / s - 1| < 1 / ((j : ℝ) + 1) := fun j =>
    exists_good_near hQ hqs h0 h1 hσ hM Nat.one_div_pos_of_nat j
  choose s₀ hs₀ H using key
  set δ : ℝ := σ ^ 2 * min (3 / 4) (σ ^ 2) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  let A : ℕ → ℕ → Prop := fun k j => 1 / ((k : ℝ) + 1) < min (s₀ j) δ
  let N : ℕ → ℕ := fun k => Nat.findGreatest (A k) k
  let tg : ℕ → ℝ := fun k => if A k (N k) then 1 / ((k : ℝ) + 1) else min (s₀ (N k)) δ / 2
  have htg0 : ∀ k, 0 < tg k := fun k => by
    dsimp only [tg]; split_ifs
    · exact Nat.one_div_pos_of_nat
    · exact half_pos (lt_min (hs₀ _) hδ0)
  have htg1 : ∀ k, tg k < min (s₀ (N k)) δ := fun k => by
    dsimp only [tg]; split_ifs with h
    · exact h
    · exact half_lt_self (lt_min (hs₀ _) hδ0)
  choose m q e1 e2 e3 e4 e5 e6 e7 e8 e9 using fun k =>
    H (N k) (tg k) (htg0 k) ((htg1 k).trans_le (min_le_left _ _))
  -- the precision improves
  have hev : ∀ j, ∀ᶠ k in atTop, A k j := fun j =>
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds (lt_min (hs₀ j) hδ0))
  have hNA : ∀ j, ∀ᶠ k in atTop, j ≤ N k ∧ A k (N k) := fun j => by
    filter_upwards [hev j, eventually_ge_atTop j] with k h2 h3
    exact ⟨Nat.le_findGreatest h3 h2, Nat.findGreatest_spec (P := A k) h3 h2⟩
  have hN : Tendsto N atTop atTop := tendsto_atTop.2 fun j => (hNA j).mono fun _ h => h.1
  have hNz : Tendsto (fun k => 1 / ((N k : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hN
  have htgA : ∀ᶠ k in atTop, tg k = 1 / ((k : ℝ) + 1) := (hNA 0).mono fun k h => ite_eq_left h.2
  have hT0 : ∀ k, 0 < Replay.clockM σ (q k) (m k) (m k) := fun k => by
    have h2 := sub_pos.2 (pow_lt_one₀ (e6 k).le (e7 k) (e2 k).ne')
    have h3 := pow_pos (e6 k) (m k)
    unfold Replay.clockM Replay.lambdaSq; positivity
  have hT2 : ∀ k, Replay.clockM σ (q k) (m k) (m k) ≤ 2 * tg k := fun k => by
    have h2 := (abs_lt.1 (e9 k)).2
    have h3 : 1 / ((N k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (N k)]
    rw [← div_le_iff₀ (htg0 k)]; linarith
  refine ⟨q, m, fun k => ⟨e3 k, e4 k, e5 k, e6 k, e7 k, e2 k, ?_⟩, ?_, tendsto_atTop_mono e1 hN, ?_, ?_⟩
  · have h2 := sub_pos.2 (pow_lt_one₀ (e6 k).le (e7 k) (e2 k).ne')
    have h3 := pow_pos (e6 k) (m k)
    have h4 : σ ^ 2 * q k ^ m k ≤ Replay.clockM σ (q k) (m k) (m k) := by
      unfold Replay.clockM Replay.lambdaSq
      refine mul_le_mul_of_nonneg_right ?_ h3.le
      rw [le_div_iff₀ h2]; nlinarith [sq_nonneg σ]
    have h5 : tg k < δ := (htg1 k).trans_le (min_le_right _ _)
    have h6 : σ ^ 2 * q k ^ m k ≤ σ ^ 2 * min (3 / 4) (σ ^ 2) := by rw [hδ] at h5; linarith [hT2 k]
    exact le_of_mul_le_mul_left h6 (by positivity)
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => by rw [Real.dist_eq]; exact (e8 k).le) hNz
  · have h2 : Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    refine squeeze_zero' (Eventually.of_forall fun k => (hT0 k).le) (htgA.mono fun k h => ?_) h2
    rw [← h]; exact hT2 k
  · intro ε hε
    have h2 : ∀ᶠ k in atTop, 1 / ((N k : ℝ) + 1) < ε / 2 ∧ 1 / ((k : ℝ) + 1) < ε / 2 ∧
        tg k = 1 / ((k : ℝ) + 1) :=
      (hNz.eventually (gt_mem_nhds (half_pos hε))).and
        (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds (half_pos hε))).and htgA)
    obtain ⟨K, hK⟩ := eventually_atTop.1 h2
    have hpos : (0 : ℝ) < 1 / ((K : ℝ) + 1) := Nat.one_div_pos_of_nat
    filter_upwards [Ioo_mem_nhdsGT hpos] with s hs
    set k := ⌊1 / s⌋₊ with hk
    have hs0 : 0 < s := hs.1
    have h3 : (k : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
    have h4 : 1 / s < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hKk : K ≤ k := by
      refine Nat.le_floor ?_
      have h5 := hs.2
      rw [lt_div_iff₀ (by positivity)] at h5
      rw [le_div_iff₀ hs0]; linarith
    obtain ⟨c1, c2, c3⟩ := hK k hKk
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hs0] at h3
    rw [div_lt_iff₀ hs0] at h4
    have hy1 : tg k / s ≤ 1 := by
      rw [c3, div_le_one hs0, div_le_iff₀ hk1]; linarith
    have hy2 : 1 - 1 / ((k : ℝ) + 1) ≤ tg k / s := by
      rw [c3, le_div_iff₀ hs0, one_sub_div hk1.ne', div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hk1.le
      rw [add_sub_cancel_right]; exact h3
    have hy0 : 0 < tg k / s := div_pos (htg0 k) hs0
    refine ⟨k, ?_⟩
    have h6 : Replay.clockM σ (q k) (m k) (m k) / s =
        Replay.clockM σ (q k) (m k) (m k) / tg k * (tg k / s) := by
      have := (htg0 k).ne'; field_simp
    have h7 := abs_lt.1 (e9 k)
    rw [h6, abs_le]
    set X := Replay.clockM σ (q k) (m k) (m k) / tg k
    have h8 : |(X - 1) * (tg k / s)| ≤ ε / 2 := by
      rw [abs_mul, abs_of_pos hy0]
      calc |X - 1| * (tg k / s) ≤ ε / 2 * 1 := mul_le_mul ((e9 k).le.trans c1.le) hy1 hy0.le (half_pos hε).le
        _ = _ := mul_one _
    have h9 := abs_le.1 h8
    constructor <;> nlinarith [h9.1, h9.2]

end Anderson3D.VarStep
