import Anderson3D.MomThmANum

/-!
# Theorem A, part 2: one group of stages for the scaled moment, and the recursion

Moment proof, step 18.

* `Mo`: the moment of `GroupStep`, alive at the boundary `n`. `Yv = t_n ^ h R ^ p Mo` with `p = 2 h`.
* **`group_Y`**: `GroupStep` and the chain bound `fwd_le` give `Y_{n'} ≤ B N + γ Y_n`, with
  `B = A K ^ p (1 + p ^ p (2 / t_0) ^ h) + ε` and `γ = A K ^ p p ^ p (μ + 1) ^ (p + 1) α⁻¹ α ^ h + ε α ^ h`, `α = t_{n'} / t_n`.
* `start_Y`: the crude bound at the start, from `start_le`.
* `end_le`: the quantity of Theorem A is at most `t_m ^ h R ^ p momSt`.
* `rec_chain`: a recursion `Y_{i+1} ≤ B + ρ_i Y_i` with `ρ_i ≤ 1/2` and `ρ_i τ_i ≤ τ_{i+1}` gives `Y_K ≤ 2 B + τ_K / τ_0 Y_0`.
-/

namespace Anderson3D.MomRun.ThmA

open scoped BigOperators
open Finset
open Anderson3D Anderson3D.StageState Anderson3D.GapC Anderson3D.Msd
open AndersonTools
open Anderson3D.Multiscale
open Anderson3D.Multiscale.MasterRepair (coreOfRun)
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry Anderson3D.AugSweep Anderson3D.Buf0
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue

noncomputable section

/-! ## A recursion of real numbers -/

/-- **The recursion forgets its start.** -/
theorem rec_chain {K : ℕ} (Y τ : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hY0 : 0 ≤ Y 0) (hτ : ∀ i, 0 < τ i)
    (hstep : ∀ i < K, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 / 2 ∧ ρ * τ i ≤ τ (i + 1) ∧ Y (i + 1) ≤ B + ρ * Y i) :
    Y K ≤ 2 * B + τ K / τ 0 * Y 0 := by
  have h : ∀ i ≤ K, Y i ≤ 2 * B + τ i / τ 0 * Y 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [div_self (hτ 0).ne', one_mul]; linarith
    | succ i ih =>
      intro hi
      obtain ⟨ρ, h0, h1, h2, h3⟩ := hstep i (by omega)
      have h4 := ih (by omega)
      have h5 : ρ * (τ i / τ 0 * Y 0) ≤ τ (i + 1) / τ 0 * Y 0 := by
        rw [← mul_assoc, ← mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2 (hτ 0).le) hY0
      have h6 : ρ * Y i ≤ ρ * (2 * B + τ i / τ 0 * Y 0) := mul_le_mul_of_nonneg_left h4 h0
      nlinarith
  exact h K le_rfl

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

/-! ## The observables of `GroupStep` -/

/-- The moment of `GroupStep`, alive at the boundary `n`. -/
def Mo (R : Rows k) (z : Hz k) (E : ℝ) (j₀ p n : ℕ) : ℝ :=
  ∑ ω, pr z ω * (if ω ∈ Al R z E j₀ n then momSt (stR R z E n ω) (Rm z) p else 0)

/-- The scaled moment `t_n ^ h R ^ p Mo`. -/
def Yv (R : Rows k) (z : Hz k) (E : ℝ) (j₀ p h n : ℕ) : ℝ := z.H.clock n ^ h * Rm z ^ p * Mo R z E j₀ p n

lemma pr_nn (z : Hz k) (ω : z.Om) : 0 ≤ pr z ω := Replay.FiniteProductSpace.prob_nonneg _ _

lemma pr_sum (z : Hz k) : ∑ ω, pr z ω = 1 := Replay.FiniteProductSpace.sum_prob_eq_one _

lemma Rm_pos (z : Hz k) : 0 < Rm z := Real.rpow_pos_of_pos (z.H.clock_pos _) _

lemma clock_anti (z : Hz k) {n n' : ℕ} (h : n ≤ n') : z.H.clock n' ≤ z.H.clock n := by
  rw [clock_eq_clock0_mul_pow z.P z.H n', clock_eq_clock0_mul_pow z.P z.H n]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one z.P.hq0.le z.P.hq_lt1.le h) (z.H.clock_pos 0).le

/-- Alive at `n` means nothing is pending at `n`. -/
lemma al_pend (R : Rows k) (z : Hz k) {E : ℝ} {j₀ n : ℕ} {ω : z.Om} (hω : ω ∈ Al R z E j₀ n) (hjn : j₀ ≤ n) (hn : n ≤ z.H.m) :
    ((runR R z ω n hn).state E).pendingSet = ∅ := by
  classical
  unfold Al at hω
  have h := (Finset.mem_filter.1 hω).2.1 n hjn le_rfl
  rwa [stR_eq R z E hn] at h

/-- Alive at `n` means every active site is coupled. -/
lemma al_coup (R : Rows k) (z : Hz k) {E : ℝ} {j₀ n : ℕ} {ω : z.Om} (hω : ω ∈ Al R z E j₀ n) (hjn : j₀ ≤ n) (hn : n ≤ z.H.m)
    (hE : E ∈ Set.Ioo z.P.u z.P.v) (hc : E ∉ ((runR R z ω n hn).cuts : Set ℝ)) :
    ∀ i ∈ ((runR R z ω n hn).state E).activeSet, (((runR R z ω n hn).state E).site i).kind = .coupled := fun _ hi =>
  quiet_coupled (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z) ω n hn hE hc
    (al_pend R z hω hjn hn) hi

/-- The clock of the state of the run. -/
lemma run_t (R : Rows k) (z : Hz k) {E : ℝ} {n : ℕ} (ω : z.Om) (hn : n ≤ z.H.m) (hE : E ∈ Set.Ioo z.P.u z.P.v)
    (hc : E ∉ ((runR R z ω n hn).cuts : Set ℝ)) : ((runR R z ω n hn).state E).t = z.H.clock n := by
  have hb0 := ((runR R z ω n hn).buf.1.1 E hE hc).1.buf
  rw [hb0.legal.t_eq, hb0.stage_eq]

/-! ## One group -/

set_option maxHeartbeats 1600000 in
/-- **One group of stages for the scaled moment.** -/
theorem group_Y (R : Rows k) (z : Hz k) {E : ℝ} (hE : E ∈ Set.Ioo z.P.u z.P.v) {j₀ n n' : ℕ} (hjn : j₀ ≤ n)
    (hn' : n' ≤ z.H.m) (hnn : n < n') {p h μ : ℕ} (hph : p = 2 * h) (hp : 1 ≤ p) {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε)
    (hGS : GroupStep (pr z) (stR R z E) (Al R z E j₀) z.H.clock (Rm z) p A ε n n')
    (hcut : ∀ ω, E ∉ ((runR R z ω n (hnn.le.trans hn')).cuts : Set ℝ))
    (ht : z.H.clock n ≤ 1 / 1000) (hαt : 2 * (z.P.C_r ^ 2 * z.H.clock n) ≤ z.H.clock n' / z.H.clock n)
    (hRL : Real.sqrt (2 / (z.H.clock 0 * z.H.clock n')) ≤ z.H.L)
    (hμ : (z.H.L : ℝ) ≤ 2 ^ μ * Real.sqrt (2 / (z.H.clock 0 * z.H.clock n')))
    (hw : z.H.clock n' ^ h * Rm z ^ p ≤ 1) :
    Yv R z E j₀ p h n' ≤ (A * Kf z.P ^ p * (1 + (p : ℝ) ^ p * (2 / z.H.clock 0) ^ h) + ε) * (z.H.L : ℝ) ^ 3 +
      (A * Kf z.P ^ p * (p : ℝ) ^ p * ((μ : ℝ) + 1) ^ (p + 1) * ((z.H.clock n' / z.H.clock n)⁻¹ *
        (z.H.clock n' / z.H.clock n) ^ h) + ε * (z.H.clock n' / z.H.clock n) ^ h) * Yv R z E j₀ p h n := by
  have hnM : n ≤ z.H.m := hnn.le.trans hn'
  set t := z.H.clock n with ht_def
  set t' := z.H.clock n' with ht'_def
  set t0 := z.H.clock 0 with ht0_def
  set α := t' / t with hα_def
  set Rw := Rm z with hRw_def
  set Rn := Real.sqrt (2 / (t0 * t')) with hRn_def
  set N : ℝ := (z.H.L : ℝ) ^ 3 with hN_def
  set KK := Kf z.P with hKK
  have htp : 0 < t := z.H.clock_pos _
  have htp' : 0 < t' := z.H.clock_pos _
  have ht0p : 0 < t0 := z.H.clock_pos _
  have hα0 : 0 < α := div_pos htp' htp
  have hα1 : α ≤ 1 := (div_le_one htp).2 (clock_anti z hnn.le)
  have hRw : 0 < Rw := Rm_pos z
  have harg : 0 < 2 / (t0 * t') := by positivity
  have hRn : 0 < Rn := Real.sqrt_pos.2 harg
  have hRn2 : Rn ^ 2 = 2 / (t0 * t') := Real.sq_sqrt harg.le
  have hRb : α / 2 * Rn ^ 2 * (t0 * t) = 1 := by
    rw [hRn2, hα_def]; field_simp
  have hN : 0 ≤ N := by positivity
  have hKK : 1 ≤ KK := Kf_one z.P
  have hKKp : 0 ≤ KK ^ p := pow_nonneg (by linarith) p
  set c := KK ^ p * (p : ℝ) ^ p * ((μ : ℝ) + 1) ^ (p + 1) * α⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  set Φ := ∑ ω, pr z ω * (if ω ∈ Al R z E j₀ n then fwdSt (stR R z E n ω) α Rw p else 0) with hΦ_def
  -- the chain bound, summed
  have key : ∀ ω, pr z ω * (if ω ∈ Al R z E j₀ n then fwdSt (stR R z E n ω) α Rw p else 0) * Rw ^ p ≤
      pr z ω * (KK ^ p * (Rw ^ p * N + (p : ℝ) ^ p * Rn ^ p * N)) +
        c * (pr z ω * (if ω ∈ Al R z E j₀ n then momSt (stR R z E n ω) Rw p else 0)) * Rw ^ p := by
    intro ω
    have hq := pr_nn z ω
    by_cases hω : ω ∈ Al R z E j₀ n
    · simp only [hω, ↓reduceIte]
      rw [stR_eq R z E hnM ω]
      have F := fwd_le R z ω n hnM ht hE (hcut ω) (al_coup R z hω hjn hnM hE (hcut ω)) hα0 hα1 hαt hRn hRb hRL hμ hRw hp
      have F' := mul_le_mul_of_nonneg_left F hq
      calc _ = pr z ω * (Rw ^ p * fwdSt ((runR R z ω n hnM).state E) α Rw p) := by ring
        _ ≤ _ := F'
        _ = _ := by rw [hc]; ring
    · simp only [hω, ↓reduceIte, mul_zero, zero_mul, add_zero]
      positivity
  have hΦ : Φ * Rw ^ p ≤ KK ^ p * (Rw ^ p * N + (p : ℝ) ^ p * Rn ^ p * N) + c * Mo R z E j₀ p n * Rw ^ p := by
    calc Φ * Rw ^ p = ∑ ω, pr z ω * (if ω ∈ Al R z E j₀ n then fwdSt (stR R z E n ω) α Rw p else 0) * Rw ^ p := by
          rw [hΦ_def, Finset.sum_mul]
      _ ≤ ∑ ω, (pr z ω * (KK ^ p * (Rw ^ p * N + (p : ℝ) ^ p * Rn ^ p * N)) +
          c * (pr z ω * (if ω ∈ Al R z E j₀ n then momSt (stR R z E n ω) Rw p else 0)) * Rw ^ p) :=
          Finset.sum_le_sum fun ω _ => key ω
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, pr_sum, one_mul, ← Finset.sum_mul, ← Finset.mul_sum]
          rfl
  -- powers of the clocks
  have e1 : t' ^ h = α ^ h * t ^ h := by rw [hα_def, div_pow]; field_simp
  have e2 : t' ^ h * Rn ^ p = (2 / t0) ^ h := by
    rw [hph, pow_mul, hRn2, ← mul_pow]; congr 1; field_simp
  have e3 : t' ^ h * Rw ^ p * Mo R z E j₀ p n = α ^ h * Yv R z E j₀ p h n := by
    unfold Yv; rw [e1]; ring
  have hGS' : Mo R z E j₀ p n' ≤ A * Φ + ε * (Mo R z E j₀ p n + N) := hGS
  have hpos : 0 ≤ t' ^ h * Rw ^ p := by positivity
  have hAt : 0 ≤ A * t' ^ h := mul_nonneg hA (pow_nonneg htp'.le h)
  have s1 := mul_le_mul_of_nonneg_left hΦ hAt
  have s2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (mul_nonneg hA hKKp)) hN
  have s3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hε) hN
  calc Yv R z E j₀ p h n' = t' ^ h * Rw ^ p * Mo R z E j₀ p n' := rfl
    _ ≤ t' ^ h * Rw ^ p * (A * Φ + ε * (Mo R z E j₀ p n + N)) := mul_le_mul_of_nonneg_left hGS' hpos
    _ = A * t' ^ h * (Φ * Rw ^ p) + ε * (t' ^ h * Rw ^ p * Mo R z E j₀ p n) + ε * (t' ^ h * Rw ^ p) * N := by ring
    _ ≤ A * t' ^ h * (KK ^ p * (Rw ^ p * N + (p : ℝ) ^ p * Rn ^ p * N) + c * Mo R z E j₀ p n * Rw ^ p) +
        ε * (t' ^ h * Rw ^ p * Mo R z E j₀ p n) + ε * (t' ^ h * Rw ^ p) * N := by linarith
    _ = A * KK ^ p * (t' ^ h * Rw ^ p) * N + A * KK ^ p * (p : ℝ) ^ p * (t' ^ h * Rn ^ p) * N +
        A * c * (t' ^ h * Rw ^ p * Mo R z E j₀ p n) + ε * (t' ^ h * Rw ^ p * Mo R z E j₀ p n) +
        ε * (t' ^ h * Rw ^ p) * N := by ring
    _ = A * KK ^ p * (t' ^ h * Rw ^ p) * N + A * KK ^ p * (p : ℝ) ^ p * (2 / t0) ^ h * N +
        A * c * (α ^ h * Yv R z E j₀ p h n) + ε * (α ^ h * Yv R z E j₀ p h n) +
        ε * (t' ^ h * Rw ^ p) * N := by rw [e2, e3]
    _ ≤ A * KK ^ p * 1 * N + A * KK ^ p * (p : ℝ) ^ p * (2 / t0) ^ h * N +
        A * c * (α ^ h * Yv R z E j₀ p h n) + ε * (α ^ h * Yv R z E j₀ p h n) + ε * 1 * N := by linarith
    _ = _ := by rw [hc]; ring

/-! ## The two ends -/

lemma Ks_pos (P : ScaleParams) : 0 < Ks P := by
  unfold Ks
  have hc := (cS_spec P).1
  have hcA := P.hcA_pos
  have hplo := plo_pos P
  have hphi := phi_pos P
  positivity

/-- **The crude bound at the start.** -/
theorem start_Y (R : Rows k) (z : Hz k) {E : ℝ} (hE : E ∈ Set.Ioo z.P.u z.P.v) {j₀ j : ℕ} (hjj : j₀ ≤ j) (hj : j ≤ z.H.m)
    (hcut : ∀ ω, E ∉ ((runR R z ω j hj).cuts : Set ℝ)) {p h : ℕ} (hp : 4 ≤ p) (hε : z.P.C_r ^ 2 * z.H.clock j ≤ 1)
    (hw : z.H.clock j ^ h * Rm z ^ p ≤ 1) :
    Yv R z E j₀ p h j ≤ (Ks z.P * p) ^ p * (1 + (z.H.clock j)⁻¹ ^ (5 * p)) * (z.H.L : ℝ) ^ 3 := by
  set t := z.H.clock j
  have htp : 0 < t := z.H.clock_pos _
  have ht1 : t ≤ 1 := z.H.clock_le_one _
  set B := (Ks z.P * p) ^ p * (Rm z ^ p + t⁻¹ ^ (5 * p)) * (z.H.L : ℝ) ^ 3 with hB
  have hB0 : 0 ≤ B := by
    have := Rm_pos z
    have := Ks_pos z.P
    positivity
  have key : ∀ ω, pr z ω * (if ω ∈ Al R z E j₀ j then momSt (stR R z E j ω) (Rm z) p else 0) * Rm z ^ p ≤ pr z ω * B := by
    intro ω
    have hq := pr_nn z ω
    by_cases hω : ω ∈ Al R z E j₀ j
    · simp only [hω, ↓reduceIte]
      rw [stR_eq R z E hj ω]
      have hb0 := ((runR R z ω j hj).buf.1.1 E hE (hcut ω)).1.buf
      have hst := run_t R z ω hj hE (hcut ω)
      have F := start_le hb0.legal (al_coup R z hω hjj hj hE (hcut ω)) (by rw [hst]; exact hε) (by rw [hst]; exact ht1)
        (Rm_pos z) hp
      rw [hst] at F
      calc _ = pr z ω * (Rm z ^ p * momSt ((runR R z ω j hj).state E) (Rm z) p) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left F hq
    · simp only [hω, ↓reduceIte, mul_zero, zero_mul]
      exact mul_nonneg hq hB0
  have hM : Mo R z E j₀ p j * Rm z ^ p ≤ B := by
    calc _ = ∑ ω, pr z ω * (if ω ∈ Al R z E j₀ j then momSt (stR R z E j ω) (Rm z) p else 0) * Rm z ^ p := by
          unfold Mo; rw [Finset.sum_mul]
      _ ≤ ∑ ω, pr z ω * B := Finset.sum_le_sum fun ω _ => key ω
      _ = B := by rw [← Finset.sum_mul, pr_sum, one_mul]
  have hth : 0 ≤ t ^ h := pow_nonneg htp.le h
  have hth1 : t ^ h ≤ 1 := pow_le_one₀ htp.le ht1
  have hinv : 0 ≤ t⁻¹ ^ (5 * p) := by positivity
  have hK0 : 0 ≤ (Ks z.P * p) ^ p * (z.H.L : ℝ) ^ 3 := by
    have := Ks_pos z.P
    positivity
  calc Yv R z E j₀ p h j = t ^ h * (Mo R z E j₀ p j * Rm z ^ p) := by unfold Yv; ring
    _ ≤ t ^ h * B := mul_le_mul_of_nonneg_left hM hth
    _ = (Ks z.P * p) ^ p * (z.H.L : ℝ) ^ 3 * (t ^ h * Rm z ^ p) + (Ks z.P * p) ^ p * (z.H.L : ℝ) ^ 3 * (t ^ h * t⁻¹ ^ (5 * p)) := by
        rw [hB]; ring
    _ ≤ (Ks z.P * p) ^ p * (z.H.L : ℝ) ^ 3 * 1 + (Ks z.P * p) ^ p * (z.H.L : ℝ) ^ 3 * (1 * t⁻¹ ^ (5 * p)) := by
        gcongr
    _ = _ := by ring

/-- The quantity of Theorem A as a sum over the whole torus. -/
lemma end_eq {P : ScaleParams} {H : HorizonConfig P} (st : GlobalStageState H.L) {t : ℝ} (ht : st.t = t) (ht0 : 0 ≤ t)
    {p h : ℕ} (hph : p = 2 * h) :
    endMom st.activeSet t st.fullRes (dT H.L) p = t ^ h * ∑ i, ∑ l, dT H.L i l ^ p * kerSt st i l := by
  set D := st.activeSet
  set F : Torus3D H.L → Torus3D H.L → ℝ := fun i l => t * ‖st.fullRes i l‖ ^ 2 * (Real.sqrt t * dT H.L i l) ^ p
  have hG : ∀ i l, t ^ h * (dT H.L i l ^ p * kerSt st i l) = if i ∈ D ∧ l ∈ D then F i l else 0 := by
    intro i l
    unfold kerSt
    by_cases hil : i ∈ D ∧ l ∈ D
    · rw [ite_eq_left hil, ite_eq_left hil]
      dsimp only [F]
      rw [ht, mul_pow, hph, pow_mul, pow_mul, Real.sq_sqrt ht0]
      ring
    · rw [ite_eq_right hil, ite_eq_right hil, mul_zero, mul_zero]
  have e2 : ∀ i, (∑ l, (if i ∈ D ∧ l ∈ D then F i l else 0)) = if i ∈ D then ∑ l ∈ D, F i l else 0 := by
    intro i
    by_cases hi : i ∈ D
    · rw [ite_eq_left hi]
      simp only [hi, true_and]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    · rw [ite_eq_right hi]
      exact Finset.sum_eq_zero fun l _ => ite_eq_right (fun h => hi h.1)
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, hG, e2]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rfl

/-- **The quantity of Theorem A is a scaled moment.** -/
lemma end_le {P : ScaleParams} {H : HorizonConfig P} (st : GlobalStageState H.L) {t Rw : ℝ} (ht : st.t = t) (ht0 : 0 ≤ t)
    (hRw : 0 < Rw) {p h : ℕ} (hph : p = 2 * h) :
    endMom st.activeSet t st.fullRes (dT H.L) p ≤ t ^ h * Rw ^ p * momSt st Rw p := by
  rw [end_eq st ht ht0 hph, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht0 h)
  exact dist_mom (st := st) (by rw [ht]; exact ht0) hRw p

end

end Anderson3D.MomRun.ThmA
