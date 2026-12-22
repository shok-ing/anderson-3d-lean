import Anderson3D.DiffuVolCol

/-!
# Diffusion, analytic part: the volume error along a run

`volErr_lim` : with damping `γ T`, cutoff `N = ⌈T⁻²⌉` and phases that differ by `O(N / L)`, the error of `vol_cmp`
tends to zero if `T → 0` and `L T⁴ → ∞`.
`tendsto_of_seqs` : a family that tends to zero along every sequence of parameters `κ n → k` does so uniformly near `k`.
-/

namespace Anderson3D.Diffu

open MeasureTheory Set Filter Topology Anderson3D Anderson3D.Operator
open scoped ENNReal BigOperators

noncomputable section

/-- Cutoff radius. -/
def Nt (T : ℝ) : ℕ := ⌈T⁻¹ ^ 2⌉₊

lemma ex_lim (k : ℕ) {c : ℝ} (hc : 0 < c) : Tendsto (fun s : ℝ => s ^ k * Real.exp (-(c * s))) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_id.const_mul_atTop hc)
  have h2 := h1.const_mul (c ^ k)⁻¹
  rw [mul_zero] at h2
  refine h2.congr fun s => ?_
  simp only [Function.comp_apply, id]
  rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hc.ne'), one_mul]

/-- Bound of the error by explicit null sequences. -/
lemma volErr_le (w : Site3D →₀ ℂ) {L : ℕ} {T γ c : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hγ : 0 < γ) (hc : 0 ≤ c) (hL : T⁻¹ ^ 4 ≤ L) :
    volErr w L (Nt T) (T * γ) (c * Nt T / L) ≤
      2 * (w1 w ^ 2 * (2 / γ * Real.exp (γ / 24 * wr w) * (T⁻¹ ^ 1 * Real.exp (-(γ / 24 * T⁻¹)))) ^ 2) +
        48 * w1 w ^ 2 / γ ^ 3 * (T⁻¹ ^ 3 * Real.exp (-(γ / 192 * T⁻¹))) +
        24000 * w1 w ^ 2 / γ ^ 3 * (T⁻¹ ^ 9 * Real.exp (-(γ / 192 * T⁻¹))) + 2 * c * w1 w ^ 2 / γ ^ 2 * (L * T ^ 4)⁻¹ := by
  set s := T⁻¹ with hs
  have hs1 : 1 ≤ s := one_le_inv_iff₀.2 ⟨hT, hT1⟩
  have hs0 : 0 < s := one_pos.trans_le hs1
  have hTs : T = s⁻¹ := (inv_inv T).symm
  have hw := w1_nonneg w
  have ht : (T * γ)⁻¹ = s / γ := by rw [mul_inv, div_eq_mul_inv]
  have hN1 : s ^ 2 ≤ Nt T := Nat.le_ceil _
  have hN2 : (Nt T : ℝ) ≤ 2 * s ^ 2 := by
    have h1 : (Nt T : ℝ) < s ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  -- entry error
  have he : entErr L (T * γ) ≤ 48 / γ ^ 2 * (s ^ 2 * Real.exp (-(γ / 192 * s))) := by
    rw [entErr, ht]
    have h1 : Real.exp (-(1 / 192 : ℝ) * (T * γ) * L) ≤ Real.exp (-(γ / 192 * s)) := by
      refine Real.exp_le_exp.2 ?_
      have h2 : s ≤ T * L := by
        rw [hTs, inv_mul_eq_div, le_div_iff₀ hs0]
        refine le_trans ?_ hL
        nlinarith [sq_nonneg (s ^ 2 - s), pow_le_pow_right₀ hs1 (show 2 ≤ 4 by norm_num)]
      nlinarith
    calc 48 * (s / γ) ^ 2 * Real.exp (-(1 / 192 : ℝ) * (T * γ) * L) ≤ 48 * (s / γ) ^ 2 * Real.exp (-(γ / 192 * s)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have he0 := entErr_nonneg L (T * γ)
  set e := Real.exp (-(γ / 192 * s))
  have hepos : 0 < e := Real.exp_pos _
  have t1 : 2 * (T * γ)⁻¹ * Real.exp (-(T * γ / 24) * ((Nt T - wr w : ℕ) : ℝ)) ≤
      2 / γ * Real.exp (γ / 24 * wr w) * (s ^ 1 * Real.exp (-(γ / 24 * s))) := by
    have h1 : Real.exp (-(T * γ / 24) * ((Nt T - wr w : ℕ) : ℝ)) ≤ Real.exp (γ / 24 * wr w) * Real.exp (-(γ / 24 * s)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h2 : (Nt T : ℝ) - wr w ≤ ((Nt T - wr w : ℕ) : ℝ) := by
        rw [sub_le_iff_le_add]; exact_mod_cast (le_tsub_add : Nt T ≤ Nt T - wr w + wr w)
      have h3 : s ^ 2 - wr w ≤ ((Nt T - wr w : ℕ) : ℝ) := by linarith
      have h4 : s - wr w ≤ T * ((Nt T - wr w : ℕ) : ℝ) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 hT.le)
        have h5 : T * s ^ 2 = s := by rw [hTs]; field_simp
        rw [mul_sub, h5]
        have : T * wr w ≤ wr w := mul_le_of_le_one_left (Nat.cast_nonneg _) hT1
        linarith
      have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ γ / 24 by positivity)
      linarith
    rw [ht]
    calc _ ≤ 2 * (s / γ) * (Real.exp (γ / 24 * wr w) * Real.exp (-(γ / 24 * s))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have t2 : (T * γ)⁻¹ * (w1 w ^ 2 * entErr L (T * γ)) ≤ 48 * w1 w ^ 2 / γ ^ 3 * (s ^ 3 * e) := by
    rw [ht]
    calc _ ≤ s / γ * (w1 w ^ 2 * (48 / γ ^ 2 * (s ^ 2 * e))) := by gcongr
      _ = _ := by ring
  have t3 : 2 * ((((2 * Nt T + 1) ^ 3 : ℕ) : ℝ) * (w1 w * entErr L (T * γ) * (2 * (w1 w * (T * γ)⁻¹)))) ≤
      24000 * w1 w ^ 2 / γ ^ 3 * (s ^ 9 * e) := by
    have h1 : (((2 * Nt T + 1) ^ 3 : ℕ) : ℝ) ≤ (5 * s ^ 2) ^ 3 := by
      push_cast
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      nlinarith
    rw [ht]
    calc _ ≤ 2 * ((5 * s ^ 2) ^ 3 * (w1 w * (48 / γ ^ 2 * (s ^ 2 * e)) * (2 * (w1 w * (s / γ))))) := by gcongr
      _ = _ := by ring
  have t4 : c * Nt T / L * (w1 w * (T * γ)⁻¹) ^ 2 ≤ 2 * c * w1 w ^ 2 / γ ^ 2 * (L * T ^ 4)⁻¹ := by
    rw [ht]
    calc _ ≤ c * (2 * s ^ 2) / L * (w1 w * (s / γ)) ^ 2 := by gcongr
      _ = _ := by rw [hTs, mul_inv, inv_pow, inv_inv]; ring
  unfold volErr
  refine add_le_add (add_le_add (add_le_add ?_ t2) t3) t4
  gcongr

theorem volErr_lim (w : Site3D →₀ ℂ) {L : ℕ → ℕ} {T : ℕ → ℝ} (hT : ∀ n, 0 < T n) (hT0 : Tendsto T atTop (𝓝 0))
    (hL : Tendsto (fun n => (L n : ℝ) * T n ^ 4) atTop atTop) {γ c : ℝ} (hγ : 0 < γ) (hc : 0 ≤ c) :
    Tendsto (fun n => volErr w (L n) (Nt (T n)) (T n * γ) (c * Nt (T n) / L n)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => (T n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hT0, Eventually.of_forall hT⟩)
  have h1 := (((ex_lim 1 (show 0 < γ / 24 by positivity)).comp hs).const_mul (2 / γ * Real.exp (γ / 24 * wr w))).pow 2
  have h2 := ((h1.const_mul (w1 w ^ 2)).const_mul 2).add (((ex_lim 3 (show 0 < γ / 192 by positivity)).comp hs).const_mul (48 * w1 w ^ 2 / γ ^ 3))
  have h3 := (h2.add (((ex_lim 9 (show 0 < γ / 192 by positivity)).comp hs).const_mul (24000 * w1 w ^ 2 / γ ^ 3))).add
    ((tendsto_inv_atTop_zero.comp hL).const_mul (2 * c * w1 w ^ 2 / γ ^ 2))
  have e0 : 2 * (w1 w ^ 2 * (2 / γ * Real.exp (γ / 24 * wr w) * 0) ^ 2) + 48 * w1 w ^ 2 / γ ^ 3 * 0 + 24000 * w1 w ^ 2 / γ ^ 3 * 0 +
      2 * c * w1 w ^ 2 / γ ^ 2 * 0 = 0 := by ring
  rw [e0] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 (Eventually.of_forall fun n => ?_) ?_
  · have h4 := entErr_nonneg (L n) (T n * γ)
    have h5 := w1_nonneg w
    have h6 := hT n
    unfold volErr; positivity
  · filter_upwards [hL.eventually_ge_atTop 1, hT0.eventually (ge_mem_nhds one_pos)] with n h4 h5
    refine volErr_le w (hT n) h5 hγ hc ?_
    have h6 : 0 < T n ^ 4 := pow_pos (hT n) 4
    rw [inv_pow, inv_le_iff_one_le_mul₀ h6]
    exact h4

/-- **Uniformity from sequences.** -/
theorem tendsto_of_seqs {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {k : X} {I : ℕ × X → ℝ≥0∞}
    (h : ∀ κ : ℕ → X, Tendsto κ atTop (𝓝 k) → Tendsto (fun n => I (n, κ n)) atTop (𝓝 0)) : Tendsto I (atTop ×ˢ 𝓝 k) (𝓝 0) := by
  by_contra hc
  rw [ENNReal.tendsto_nhds_zero] at hc
  push Not at hc
  obtain ⟨ε, hε, hf⟩ := hc
  obtain ⟨ns, h1, h2⟩ := exists_seq_forall_of_frequently hf
  obtain ⟨φ, hφ, hm⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_fst.comp h1)
  set a : ℕ → ℕ := (Prod.fst ∘ ns) ∘ φ with ha
  have hκ : Tendsto (fun m => (ns (φ m)).2) atTop (𝓝 k) := (tendsto_snd.comp h1).comp hφ.tendsto_atTop
  set κ' : ℕ → X := Function.extend a (fun m => (ns (φ m)).2) fun _ => k with hκ'
  have h3 : Tendsto κ' atTop (𝓝 k) := by
    rw [tendsto_def]
    intro U hU
    obtain ⟨m0, hm0⟩ := eventually_atTop.1 (hκ.eventually hU)
    refine mem_atTop_sets.2 ⟨a m0, fun n hn => ?_⟩
    change κ' n ∈ U
    by_cases hr : ∃ m, a m = n
    · obtain ⟨m, rfl⟩ := hr
      rw [hκ', hm.injective.extend_apply]
      exact hm0 m (hm.le_iff_le.1 hn)
    · rw [hκ', Function.extend_apply' _ _ _ hr]
      exact mem_of_mem_nhds hU
  have h4 := (h κ' h3).comp hm.tendsto_atTop
  obtain ⟨m, hm2⟩ := ((ENNReal.tendsto_nhds_zero.1 h4) ε hε).exists
  have h5 : κ' (a m) = (ns (φ m)).2 := by rw [hκ', hm.injective.extend_apply]
  simp only [Function.comp_apply] at hm2
  change I (a m, κ' (a m)) ≤ ε at hm2
  rw [h5] at hm2
  exact absurd hm2 (not_le.2 (h2 (φ m)))

end

end Anderson3D.Diffu
