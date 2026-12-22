import Anderson3D.MomThmAReal

/-!
# Step 18 at one horizon

Moment proof, step 18. At one horizon, one energy and one order `p`, with the groups of `K` stages, the boundaries
`j, j + K, …, m` (`j` the first boundary `≥ j₀` congruent to `m` modulo `K`), and explicit numerical conditions:

* `horizon_bound`: the average of Theorem A over the good samples is at most `(8 (C₁ p) ^ p + (C₃ p) ^ p) N`.
  The alive samples are bounded by the recursion (`group_Y`, `rec_chain`, `start_Y`), the good samples dead by an inner failure by the crude
  bound (`crude_le`) times `P(Num(E))` (`numEv_prob`).
-/

set_option linter.unusedSectionVars false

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

/-! ## Clocks -/

section Clocks

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

lemma clock_add (z : Hz k) (n K : ℕ) : z.H.clock (n + K) = z.H.clock n * z.P.q ^ K := by
  unfold HorizonConfig.clock Replay.clockM; rw [pow_add]; ring

/-- The weight of a late stage is at most one. -/
lemma hw_le (z : Hz k) {n p h : ℕ} (hn : z.H.clock n ≤ (z.H.clock z.H.m) ^ (1 / 100 : ℝ)) (hph : p = 2 * h) :
    z.H.clock n ^ h * Rm z ^ p ≤ 1 := by
  subst hph
  set t := z.H.clock z.H.m with ht_def
  have ht0 : 0 < t := z.H.clock_pos _
  have ht1 : t ≤ 1 := z.H.clock_le_one _
  have h1 : z.H.clock n ^ h ≤ (t ^ (1 / 100 : ℝ)) ^ h := pow_le_pow_left₀ (z.H.clock_pos n).le hn h
  have e : (t ^ (1 / 100 : ℝ)) ^ h * Rm z ^ (2 * h) = t ^ ((h : ℝ) * (1 / 100 - 4 / 10 ^ 20)) := by
    unfold Rm
    rw [← ht_def, ← Real.rpow_mul_natCast ht0.le, ← Real.rpow_mul_natCast ht0.le, ← Real.rpow_add ht0]
    congr 1; push_cast; ring
  calc z.H.clock n ^ h * Rm z ^ (2 * h) ≤ (t ^ (1 / 100 : ℝ)) ^ h * Rm z ^ (2 * h) :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (Rm_pos z).le _)
    _ = _ := e
    _ ≤ 1 := Real.rpow_le_one ht0.le ht1 (mul_nonneg (Nat.cast_nonneg _) (by norm_num))

/-- **The first clock of the run**: `t_{j₀} ≥ min (σ ^ 2) (3 / 4) t_m ^ (1 / 100)`. -/
lemma clock_start_ge (z : Hz k) {j₀ : ℕ} (hj : IsStart z j₀) :
    min (z.σ ^ 2) (3 / 4) * (z.H.clock z.H.m) ^ (1 / 100 : ℝ) ≤ z.H.clock j₀ := by
  have he1 : (z.H.clock z.H.m) ^ (1 / 100 : ℝ) ≤ 1 :=
    Real.rpow_le_one (z.H.clock_pos _).le (z.H.clock_le_one _) (by norm_num)
  have he0 : 0 ≤ (z.H.clock z.H.m) ^ (1 / 100 : ℝ) := Real.rpow_nonneg (z.H.clock_pos _).le _
  rcases Nat.eq_zero_or_pos j₀ with h0 | h0
  · subst h0
    have h2 : z.σ ^ 2 ≤ z.H.clock 0 := by
      have h3 := sigma_sq_le_lambdaSq z
      unfold HorizonConfig.clock Replay.clockM
      rw [pow_zero, mul_one]; exact h3
    calc min (z.σ ^ 2) (3 / 4) * (z.H.clock z.H.m) ^ (1 / 100 : ℝ) ≤ z.σ ^ 2 * 1 :=
          mul_le_mul (min_le_left _ _) he1 he0 (by positivity)
      _ ≤ _ := by rw [mul_one]; exact h2
  · obtain ⟨i, rfl⟩ : ∃ i, j₀ = i + 1 := ⟨j₀ - 1, by omega⟩
    have hz := hj.2.2 i (by omega)
    have e1 : z.H.clock i = Real.exp (-(1 * z.H.zClock i)) := by
      rw [exp_neg_mul_zClock z.P z.H i 1, Real.rpow_one]
    have e2 := clock_rpow z (1 / 100)
    have h3 : (z.H.clock z.H.m) ^ (1 / 100 : ℝ) ≤ z.H.clock i := by
      rw [e1, e2]
      have hSz : Sz z = z.H.zClock z.H.m := rfl
      exact Real.exp_le_exp.2 (by rw [hSz]; linarith)
    rw [z.H.clock_succ i]
    have hq := z.P.hq_lo
    calc min (z.σ ^ 2) (3 / 4) * (z.H.clock z.H.m) ^ (1 / 100 : ℝ) ≤ 3 / 4 * z.H.clock i :=
          mul_le_mul (min_le_right _ _) h3 he0 (by norm_num)
      _ ≤ z.P.q * z.H.clock i := mul_le_mul_of_nonneg_right hq.le (z.H.clock_pos _).le

/-- The number of dyadic scales up to the side: `log₂ L + 2 ≤ 33 S`. -/
lemma log_le (z : Hz k) (hL : (z.H.L : ℝ) ≤ 4 * (z.H.clock z.H.m) ^ (-20 : ℝ)) (hS : 1 ≤ Sz z) :
    ((Nat.log 2 z.H.L : ℕ) : ℝ) + 2 ≤ 33 * Sz z := by
  set n := Nat.log 2 z.H.L
  have hL0 : z.H.L ≠ 0 := NeZero.ne _
  have h1 : 2 ^ n ≤ z.H.L := Nat.pow_log_le_self 2 hL0
  have h2 : (2 : ℝ) ^ n ≤ 4 * Real.exp (20 * Sz z) := by
    have : ((2 ^ n : ℕ) : ℝ) ≤ z.H.L := by exact_mod_cast h1
    push_cast at this
    rw [clock_rpow] at hL
    refine this.trans (hL.trans (le_of_eq ?_)); congr 2; ring
  have h3 : (n : ℝ) * Real.log 2 ≤ Real.log 4 + 20 * Sz z := by
    have := Real.log_le_log (by positivity) h2
    rwa [Real.log_pow, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at this
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have h5 : (n : ℝ) * Real.log 2 ≤ (2 + 29 * Sz z) * Real.log 2 := by nlinarith
  have h6 : (n : ℝ) ≤ 2 + 29 * Sz z := le_of_mul_le_mul_right h5 (by linarith)
  linarith

end Clocks

/-! ## Moments -/

lemma card_T (L : ℕ) [NeZero L] : (Fintype.card (Torus3D L) : ℝ) = (L : ℝ) ^ 3 := by
  have : Fintype.card (Torus3D L) = L ^ 3 := by simp [Torus3D, ZMod.card]
  rw [this]; push_cast; rfl

section Moments

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

lemma ker_nn {P : ScaleParams} {H : HorizonConfig P} (st : GlobalStageState H.L) (ht : 0 ≤ st.t) (i l : Torus3D H.L) :
    0 ≤ kerSt st i l := by
  unfold kerSt; split_ifs
  · positivity
  · exact le_rfl

lemma momSt_nn {P : ScaleParams} {H : HorizonConfig P} (st : GlobalStageState H.L) (ht : 0 ≤ st.t) {Rw : ℝ} (hRw : 0 < Rw)
    (p : ℕ) : 0 ≤ momSt st Rw p := by
  have h := dist_mom (st := st) ht hRw p
  have h0 : 0 ≤ ∑ i, ∑ l, dT H.L i l ^ p * kerSt st i l :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => mul_nonneg (pow_nonneg (dT_met.nn i l) _) (ker_nn st ht i l)
  exact (mul_nonneg_iff_of_pos_left (pow_pos hRw p)).1 (h0.trans h)

lemma Mo_nn (R : Rows k) (z : Hz k) {E : ℝ} (hE : E ∈ Set.Ioo z.P.u z.P.v) {j₀ p n : ℕ} (hn : n ≤ z.H.m)
    (hcut : ∀ ω, E ∉ ((runR R z ω n hn).cuts : Set ℝ)) : 0 ≤ Mo R z E j₀ p n := by
  unfold Mo
  refine Finset.sum_nonneg fun ω _ => mul_nonneg (pr_nn z ω) ?_
  split_ifs
  · rw [stR_eq R z E hn ω]
    exact momSt_nn _ (by rw [run_t R z ω hn hE (hcut ω)]; exact (z.H.clock_pos _).le) (Rm_pos z) p
  · exact le_rfl

lemma endMom_nn {P : ScaleParams} {H : HorizonConfig P} (st : GlobalStageState H.L) {t : ℝ} (ht : 0 ≤ t) (p : ℕ) :
    0 ≤ endMom st.activeSet t st.fullRes (dT H.L) p := by
  unfold endMom
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
    mul_nonneg (mul_nonneg ht (sq_nonneg _)) (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (dT_met.nn i l)) _)

/-- **The crude bound** at the last boundary, for every sample, from the legal state alone. -/
lemma crude_le (R : Rows k) (z : Hz k) {E : ℝ} (hE : E ∈ Set.Ioo z.P.u z.P.v) (ω : z.Om)
    (hc : E ∉ ((runR R z ω z.H.m le_rfl).cuts : Set ℝ)) {p h : ℕ} (hph : p = 2 * h) (hp : 4 ≤ p) :
    endMom (stR R z E z.H.m ω).activeSet (z.H.clock z.H.m) (stR R z E z.H.m ω).fullRes (dT z.H.L) p ≤
      (z.H.L : ℝ) ^ 3 * ((p : ℝ) ^ p * (8788 * Real.exp (z.P.C_met / 12) * ((48 / cS z.P) ^ 3) ^ p *
        ((z.H.clock z.H.m)⁻¹) ^ (5 * p))) := by
  rw [stR_eq R z E le_rfl ω]
  have ht := run_t R z ω le_rfl hE hc
  have hleg := ((runR R z ω z.H.m le_rfl).buf.1.1 E hE hc).1.buf.legal
  have ht0 := (z.H.clock_pos z.H.m).le
  have ht1 := z.H.clock_le_one z.H.m
  rw [end_eq _ ht ht0 hph]
  set st := (runR R z ω z.H.m le_rfl).state E
  set B := (p : ℝ) ^ p * (8788 * Real.exp (z.P.C_met / 12) * ((48 / cS z.P) ^ 3) ^ p * ((z.H.clock z.H.m)⁻¹) ^ (5 * p))
  have hrow : ∀ i, ∑ l, dT z.H.L i l ^ p * kerSt st i l ≤ B := by
    intro i
    have := dist_row hleg (by rw [ht]; exact ht1) hp i
    rwa [ht] at this
  have hs0 : 0 ≤ ∑ i, ∑ l, dT z.H.L i l ^ p * kerSt st i l :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (pow_nonneg (dT_met.nn i l) _) (ker_nn st (by rw [ht]; exact ht0) i l)
  calc z.H.clock z.H.m ^ h * ∑ i, ∑ l, dT z.H.L i l ^ p * kerSt st i l ≤ 1 * ∑ i, ∑ l, dT z.H.L i l ^ p * kerSt st i l :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ ht0 ht1) hs0
    _ ≤ ∑ _i : Torus3D z.H.L, B := by rw [one_mul]; exact Finset.sum_le_sum fun i _ => hrow i
    _ = (z.H.L : ℝ) ^ 3 * B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_T]

end Moments

/-! ## One horizon -/

section Horizon

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

set_option maxHeartbeats 1600000 in
open Classical in
/-- **Theorem A at one horizon**, under explicit numerical conditions. -/
theorem horizon_bound (R : Rows k) (z : Hz k) {E : ℝ} (hE : E ∈ Set.Ioo z.P.u z.P.v)
    (hcuts : ∀ ω n (hn : n ≤ z.H.m), E ∉ ((runR R z ω n hn).cuts : Set ℝ)) (hoff : E ∉ offU R z)
    {j₀ r : ℕ} (hj₀ : IsStart z j₀)
    (hgood : ∀ ω ∉ badEv (coreOfRun (R.inp z) (R.geo z)) j₀ r, ∀ n (hn : n ≤ z.H.m), j₀ ≤ n →
        E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω n hn).cuts : Set ℝ) →
        ((repairedRun z.P z.H z.S0 (R.inp z) ω n hn).state E).pendingSet = ∅)
    {p h K : ℕ} (hph : p = 2 * h) (hp : 4 ≤ p) (hK : 1 ≤ K) {A₀ c β : ℝ} (hA₀ : 1 ≤ A₀) (hβ0 : 0 < β)
    (hβ8 : β ^ 8 = z.P.q ^ K)
    (hG : ∀ n, j₀ ≤ n → n + K ≤ z.H.m →
      GroupStep (pr z) (stR R z E) (Al R z E j₀) z.H.clock (Rm z) p (A₀ ^ p) (Real.exp (-(c * Sz z))) n (n + K))
    (hε : Real.exp (-(c * Sz z)) ≤ 1 / 4)
    (hx : A₀ * Kf z.P * p * (((Nat.log 2 z.H.L + 1 : ℕ) : ℝ) + 1) ^ 2 * β ≤ 1 / 4)
    (he1 : (z.H.clock z.H.m) ^ (1 / 100 : ℝ) ≤ 1 / 1000)
    (he2 : 2 * (z.P.C_r ^ 2 * (z.H.clock z.H.m) ^ (1 / 100 : ℝ)) ≤ z.P.q ^ K)
    (he3 : z.P.C_r ^ 2 * (z.H.clock z.H.m) ^ (1 / 100 : ℝ) ≤ 1)
    (hRL : ∀ n ≤ z.H.m, Real.sqrt (2 / (z.H.clock 0 * z.H.clock n)) ≤ z.H.L)
    (hstart : z.H.clock z.H.m ≤ (z.H.clock j₀ * z.P.q ^ K) ^ 41)
    (hnum : (z.H.m : ℝ) * (z.H.L : ℝ) ^ 3 * (8788 * Real.exp (z.P.C_met / 12)) * ((z.H.clock z.H.m)⁻¹) ^ (5 * p) *
      Real.exp (-k.KS.c_fail * (z.H.clock j₀) ^ (-k.KS.γ_fail)) ≤ 1) :
    ∑ ω ∈ univ.filter (fun ω => ω ∉ badEv (coreOfRun (R.inp z) (R.geo z)) j₀ r),
      pr z ω * endMom (stR R z E z.H.m ω).activeSet (z.H.clock z.H.m) (stR R z E z.H.m ω).fullRes (dT z.H.L) p ≤
      (8 * (A₀ * Kf z.P * max 1 (Ks z.P) * (1 + 2 / z.σ ^ 2) * p) ^ p + ((48 / cS z.P) ^ 3 * p) ^ p) *
        Fintype.card (Torus3D z.H.L) := by
  set m := z.H.m with hm_def
  set N : ℝ := (z.H.L : ℝ) ^ 3 with hN_def
  set μ := Nat.log 2 z.H.L + 1 with hμ_def
  set ε := Real.exp (-(c * Sz z)) with hε_def
  set q := z.P.q with hq_def
  set C1 := A₀ * Kf z.P * max 1 (Ks z.P) * (1 + 2 / z.σ ^ 2) with hC1_def
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have hN0 : 0 ≤ N := by positivity
  have hq0 : 0 < q := z.P.hq0
  have hq1 : q < 1 := z.P.hq_lt1
  have hjm : j₀ ≤ m := hj₀.1.trans z.H.hJ_le
  have hp1 : 1 ≤ p := by omega
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hA0 : 0 ≤ A₀ := by linarith
  have hKf : 1 ≤ Kf z.P := Kf_one z.P
  have hKs := Ks_pos z.P
  have hβ1 : β ≤ 1 := by
    have : β ^ 8 ≤ 1 ^ 8 := by rw [hβ8, one_pow]; exact pow_le_one₀ hq0.le hq1.le
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le_one this
  have hlate : ∀ n, j₀ ≤ n → z.H.clock n ≤ (z.H.clock m) ^ (1 / 100 : ℝ) := fun n hn => clock_late hj₀.2.1 hn
  have hw : ∀ n, j₀ ≤ n → z.H.clock n ^ h * Rm z ^ p ≤ 1 := fun n hn => hw_le z (hlate n hn) hph
  have hCr : 0 ≤ z.P.C_r ^ 2 := sq_nonneg _
  -- the boundaries
  set NG := (m - j₀) / K with hNG
  set j := m - K * NG with hj_def
  have hKN : K * NG ≤ m - j₀ := Nat.mul_div_le (m - j₀) K
  have hjj : j₀ ≤ j := by omega
  have hjK : j - j₀ ≤ K := by
    have h1 := Nat.mod_lt (m - j₀) (by omega : 0 < K)
    have h2 : K * NG + (m - j₀) % K = m - j₀ := by rw [hNG]; exact Nat.div_add_mod (m - j₀) K
    omega
  have hbm : j + K * NG = m := by omega
  have hjm' : j ≤ m := by omega
  set Y : ℕ → ℝ := fun i => Yv R z E j₀ p h (j + K * i) with hY_def
  set Bg := (A₀ ^ p * Kf z.P ^ p * (1 + (p : ℝ) ^ p * (2 / z.H.clock 0) ^ h) + ε) * N with hBg_def
  have hBg0 : 0 ≤ Bg := by
    have : 0 ≤ A₀ ^ p * Kf z.P ^ p * (1 + (p : ℝ) ^ p * (2 / z.H.clock 0) ^ h) := by
      have := z.H.clock_pos 0
      positivity
    positivity
  -- one group
  have hstep : ∀ i < NG, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 / 2 ∧ ρ * (β ^ p) ^ i ≤ (β ^ p) ^ (i + 1) ∧ Y (i + 1) ≤ Bg + ρ * Y i := by
    intro i hi
    have hn1 : j + K * i + K = j + K * (i + 1) := by ring
    have hnK : j + K * i + K ≤ m := by
      rw [hn1, ← hbm]; exact Nat.add_le_add_left (Nat.mul_le_mul_left K (by omega)) j
    have hjn : j₀ ≤ j + K * i := hjj.trans (Nat.le_add_right _ _)
    have hcl := clock_add z (j + K * i) K
    have hn0 := z.H.clock_pos (j + K * i)
    have hratio : z.H.clock (j + K * i + K) / z.H.clock (j + K * i) = q ^ K := by
      rw [hcl, ← hq_def]; field_simp
    have ht : z.H.clock (j + K * i) ≤ 1 / 1000 := (hlate _ hjn).trans he1
    have hαt : 2 * (z.P.C_r ^ 2 * z.H.clock (j + K * i)) ≤ z.H.clock (j + K * i + K) / z.H.clock (j + K * i) := by
      rw [hratio]
      refine le_trans ?_ he2
      have := mul_le_mul_of_nonneg_left (hlate _ hjn) hCr
      linarith
    have hμL : (z.H.L : ℝ) ≤ 2 ^ μ * Real.sqrt (2 / (z.H.clock 0 * z.H.clock (j + K * i + K))) := by
      have h1 : z.H.L < 2 ^ μ := Nat.lt_pow_succ_log_self (by norm_num) _
      have h1' : (z.H.L : ℝ) < 2 ^ μ := by exact_mod_cast h1
      have h2 : 1 ≤ Real.sqrt (2 / (z.H.clock 0 * z.H.clock (j + K * i + K))) := by
        rw [Real.one_le_sqrt]
        have a1 := z.H.clock_pos 0
        have a2 := z.H.clock_pos (j + K * i + K)
        have a3 := z.H.clock_le_one 0
        have a4 := z.H.clock_le_one (j + K * i + K)
        rw [one_le_div (by positivity)]
        nlinarith
      have h3 : (0 : ℝ) ≤ 2 ^ μ := by positivity
      nlinarith
    have hg := group_Y R z hE hjn hnK (by omega) (μ := μ) hph hp1 (pow_nonneg hA0 p) hε0 (hG _ hjn hnK)
      (fun ω => hcuts ω _ _) ht hαt (hRL _ hnK) hμL (hw _ (by omega))
    rw [hratio, ← hβ8] at hg
    have hγ := gamma_le (μ := μ) hA0 (by linarith : (0 : ℝ) ≤ Kf z.P) hβ0 hβ1 hε hph hp
      (by have : (((Nat.log 2 z.H.L + 1 : ℕ) : ℝ) + 1) = (μ : ℝ) + 1 := rfl
          rw [← this]; exact hx)
    set ρ := A₀ ^ p * Kf z.P ^ p * (p : ℝ) ^ p * ((μ : ℝ) + 1) ^ (p + 1) * ((β ^ 8)⁻¹ * (β ^ 8) ^ h) + ε * (β ^ 8) ^ h
      with hρ_def
    have hρ0 : 0 ≤ ρ := by
      have : 0 ≤ (β ^ 8)⁻¹ := by positivity
      have : 0 ≤ Kf z.P := by linarith
      positivity
    have hβp : 0 ≤ β ^ p := pow_nonneg hβ0.le p
    have hβp1 : β ^ p ≤ 1 := pow_le_one₀ hβ0.le hβ1
    refine ⟨ρ, hρ0, by linarith, ?_, ?_⟩
    · rw [pow_succ]
      have hτ : 0 ≤ (β ^ p) ^ i := pow_nonneg hβp i
      nlinarith
    · show Yv R z E j₀ p h (j + K * (i + 1)) ≤ Bg + ρ * Yv R z E j₀ p h (j + K * i)
      rw [← hn1]
      exact hg
  -- the recursion
  have hY0 : 0 ≤ Y 0 := by
    show 0 ≤ Yv R z E j₀ p h (j + K * 0)
    unfold Yv
    exact mul_nonneg (mul_nonneg (pow_nonneg (z.H.clock_pos _).le _) (pow_nonneg (Rm_pos z).le _))
      (Mo_nn R z hE (by omega) (fun ω => hcuts ω _ _))
  have hrec := rec_chain (K := NG) Y (fun i => (β ^ p) ^ i) hBg0 hY0 (fun i => pow_pos (pow_pos hβ0 p) i) hstep
  simp only [pow_zero, div_one] at hrec
  have hYm : Y NG = Yv R z E j₀ p h m := by show Yv R z E j₀ p h (j + K * NG) = _; rw [hbm]
  have hYj : Y 0 = Yv R z E j₀ p h j := by show Yv R z E j₀ p h (j + K * 0) = _; rw [mul_zero, add_zero]
  rw [hYm, hYj] at hrec
  -- the start
  have hstY := start_Y R z hE hjj hjm' (fun ω => hcuts ω _ _) hp
    (by have := mul_le_mul_of_nonneg_left (hlate j hjj) hCr; linarith) (hw j hjj)
  have htj := z.H.clock_pos j
  have hclj : z.H.clock m = z.H.clock j * q ^ (K * NG) := by rw [← clock_add z j (K * NG), hbm]
  have hjge : z.H.clock j₀ * q ^ K ≤ z.H.clock j := by
    have e : z.H.clock j = z.H.clock j₀ * q ^ (j - j₀) := by
      rw [← clock_add z j₀ (j - j₀)]; congr 1; omega
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hjK) (z.H.clock_pos _).le
  have hfac : (β ^ p) ^ NG * (1 + (z.H.clock j)⁻¹ ^ (5 * p)) ≤ 2 := by
    set b' := β ^ NG with hb'
    have hb'0 : 0 < b' := pow_pos hβ0 _
    have hb'1 : b' ≤ 1 := pow_le_one₀ hβ0.le hβ1
    have hb8 : b' ^ 8 = z.H.clock m / z.H.clock j := by
      rw [hb', ← pow_mul, mul_comm, pow_mul, hβ8, ← pow_mul, hclj]; field_simp
    have hm41 : z.H.clock m ≤ z.H.clock j ^ 41 :=
      hstart.trans (pow_le_pow_left₀ (by have := z.H.clock_pos j₀; positivity) hjge 41)
    have hb5 : b' ≤ z.H.clock j ^ 5 := by
      refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) ?_
      rw [hb8, ← pow_mul, div_le_iff₀ htj]
      calc z.H.clock m ≤ z.H.clock j ^ 41 := hm41
        _ = z.H.clock j ^ (5 * 8) * z.H.clock j := by ring
    have e1 : (β ^ p) ^ NG = b' ^ p := by rw [hb', ← pow_mul, ← pow_mul, mul_comm]
    have h1 : b' ^ p ≤ 1 := pow_le_one₀ hb'0.le hb'1
    have h2 : b' ^ p * (z.H.clock j)⁻¹ ^ (5 * p) ≤ 1 := by
      have e2 : b' ^ p * (z.H.clock j)⁻¹ ^ (5 * p) = (b' * ((z.H.clock j)⁻¹) ^ 5) ^ p := by
        rw [mul_pow, ← pow_mul ((z.H.clock j)⁻¹) 5 p]
      rw [e2]
      refine pow_le_one₀ (by positivity) ?_
      rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact hb5
    rw [e1]; nlinarith
  have hKsp : 0 ≤ (Ks z.P * p) ^ p := by positivity
  have hYm : Yv R z E j₀ p h m ≤ 2 * Bg + 2 * (Ks z.P * p) ^ p * N := by
    have hβN : 0 ≤ (β ^ p) ^ NG := by positivity
    have := mul_le_mul_of_nonneg_left hstY hβN
    have h3 : (β ^ p) ^ NG * ((Ks z.P * p) ^ p * (1 + (z.H.clock j)⁻¹ ^ (5 * p)) * N) ≤ 2 * (Ks z.P * p) ^ p * N := by
      have := mul_le_mul_of_nonneg_left hfac (mul_nonneg hKsp hN0)
      nlinarith
    linarith
  -- the constants of the alive part
  have hσ := z.hσ0
  have hσt : z.σ ^ 2 ≤ z.H.clock 0 := by
    have h3 := sigma_sq_le_lambdaSq z
    unfold HorizonConfig.clock Replay.clockM
    rw [pow_zero, mul_one]; exact h3
  have hBg : Bg ≤ 3 * (C1 * p) ^ p * N := by
    have := bg_le (Ks := Ks z.P) hA₀ hKf hσ hσt (by linarith : ε ≤ 1) (by omega : h ≤ p) hp1
    rw [hBg_def]
    exact mul_le_mul_of_nonneg_right this hN0
  have hKsC : (Ks z.P * p) ^ p ≤ (C1 * p) ^ p := by
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ (by linarith)) p
    have hD : 1 ≤ 1 + 2 / z.σ ^ 2 := by have : 0 ≤ 2 / z.σ ^ 2 := by positivity
                                        linarith
    have hAK : 1 ≤ A₀ * Kf z.P := one_le_mul_of_one_le_of_one_le hA₀ hKf
    calc Ks z.P ≤ max 1 (Ks z.P) := le_max_right _ _
      _ = 1 * max 1 (Ks z.P) * 1 := by ring
      _ ≤ (A₀ * Kf z.P) * max 1 (Ks z.P) * (1 + 2 / z.σ ^ 2) := by
          have : 0 ≤ max 1 (Ks z.P) := (zero_le_one).trans (le_max_left _ _)
          gcongr
      _ = C1 := by rw [hC1_def]
  have hAlive : Yv R z E j₀ p h m ≤ 8 * (C1 * p) ^ p * N := by nlinarith
  -- the sum: alive samples and samples dead by an inner failure
  set crude := N * ((p : ℝ) ^ p * (8788 * Real.exp (z.P.C_met / 12) * ((48 / cS z.P) ^ 3) ^ p *
    ((z.H.clock m)⁻¹) ^ (5 * p))) with hcrude
  have hcr0 : 0 ≤ crude := by
    have := Real.exp_pos (z.P.C_met / 12)
    have := (cS_spec z.P).1
    have := z.H.clock_pos m
    positivity
  set f1 : z.Om → ℝ := fun ω => pr z ω * (if ω ∈ Al R z E j₀ m then
    z.H.clock m ^ h * Rm z ^ p * momSt (stR R z E m ω) (Rm z) p else 0) with hf1
  set f2 : z.Om → ℝ := fun ω => if ω ∈ numEv R z E j₀ then pr z ω * crude else 0 with hf2
  have hf2n : ∀ ω, 0 ≤ f2 ω := by
    intro ω
    rw [hf2]
    dsimp only
    split_ifs
    · exact mul_nonneg (pr_nn z ω) hcr0
    · exact le_rfl
  have hpt : ∀ ω : z.Om, ω ∉ badEv (coreOfRun (R.inp z) (R.geo z)) j₀ r →
      pr z ω * endMom (stR R z E m ω).activeSet (z.H.clock m) (stR R z E m ω).fullRes (dT z.H.L) p ≤ f1 ω + f2 ω := by
    intro ω hω'
    have hf2p := hf2n ω
    have hq := pr_nn z ω
    have hst : (stR R z E m ω).t = z.H.clock m := by rw [stR_eq R z E le_rfl ω]; exact run_t R z ω le_rfl hE (hcuts ω _ _)
    by_cases hA : ω ∈ Al R z E j₀ m
    · have h1 := end_le (stR R z E m ω) hst (z.H.clock_pos _).le (Rm_pos z) hph
      have h2 : f1 ω = pr z ω * (z.H.clock m ^ h * Rm z ^ p * momSt (stR R z E m ω) (Rm z) p) := by
        simp only [hf1]; rw [ite_eq_left hA]
      rw [h2]
      have := mul_le_mul_of_nonneg_left h1 hq
      linarith
    · have hnum' : ω ∈ numEv R z E j₀ := by
        by_contra hn
        exact hA (alive_of_good R z (hgood ω hω') (hcuts ω) hω' hn)
      have h1 : f1 ω = 0 := by simp only [hf1]; rw [ite_eq_right hA, mul_zero]
      have h2 : f2 ω = pr z ω * crude := by simp only [hf2]; rw [ite_eq_left hnum']
      rw [h1, h2, zero_add]
      refine mul_le_mul_of_nonneg_left ?_ hq
      have := crude_le R z hE ω (hcuts ω _ _) hph hp
      rw [hcrude]; exact this
  have hf1n : ∀ ω, 0 ≤ f1 ω := by
    intro ω
    rw [hf1]
    refine mul_nonneg (pr_nn z ω) ?_
    split_ifs
    · refine mul_nonneg (mul_nonneg (pow_nonneg (z.H.clock_pos _).le _) (pow_nonneg (Rm_pos z).le _)) ?_
      rw [stR_eq R z E le_rfl ω]
      exact momSt_nn _ (by rw [run_t R z ω le_rfl hE (hcuts ω _ _)]; exact (z.H.clock_pos _).le) (Rm_pos z) p
    · exact le_rfl
  have hsum1 : ∑ ω, f1 ω = Yv R z E j₀ p h m := by
    unfold Yv Mo
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [hf1]
    dsimp only
    split_ifs <;> ring
  have hsum2 : ∑ ω, f2 ω = (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)).eventProb
      (numEv R z E j₀) * crude := by
    rw [hf2]
    dsimp only
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul]
    rfl
  have hP := numEv_prob R z hE hoff hcuts j₀
  have hdead : ∑ ω, f2 ω ≤ ((48 / cS z.P) ^ 3 * p) ^ p * N := by
    rw [hsum2]
    have hev0 : 0 ≤ (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m _ _ (privSpace z.I)).eventProb (numEv R z E j₀) :=
      Replay.FiniteProductSpace.eventProb_nonneg _ _
    refine (mul_le_mul_of_nonneg_right hP hcr0).trans ?_
    rw [card_T, hcrude]
    have hC3 : 0 ≤ ((48 / cS z.P) ^ 3 * p) ^ p * N := by
      have := (cS_spec z.P).1
      positivity
    have e : (m : ℝ) * N * Real.exp (-k.KS.c_fail * z.H.clock j₀ ^ (-k.KS.γ_fail)) *
        (N * ((p : ℝ) ^ p * (8788 * Real.exp (z.P.C_met / 12) * ((48 / cS z.P) ^ 3) ^ p * (z.H.clock m)⁻¹ ^ (5 * p)))) =
        (((48 / cS z.P) ^ 3 * p) ^ p * N) * ((m : ℝ) * N * (8788 * Real.exp (z.P.C_met / 12)) *
          (z.H.clock m)⁻¹ ^ (5 * p) * Real.exp (-k.KS.c_fail * z.H.clock j₀ ^ (-k.KS.γ_fail))) := by ring
    rw [e]
    calc _ ≤ (((48 / cS z.P) ^ 3 * p) ^ p * N) * 1 := mul_le_mul_of_nonneg_left hnum hC3
      _ = _ := mul_one _
  calc ∑ ω ∈ univ.filter (fun ω => ω ∉ badEv (coreOfRun (R.inp z) (R.geo z)) j₀ r),
        pr z ω * endMom (stR R z E m ω).activeSet (z.H.clock m) (stR R z E m ω).fullRes (dT z.H.L) p
      ≤ ∑ ω ∈ univ.filter (fun ω => ω ∉ badEv (coreOfRun (R.inp z) (R.geo z)) j₀ r), (f1 ω + f2 ω) :=
        Finset.sum_le_sum fun ω hω => hpt ω (Finset.mem_filter.1 hω).2
    _ ≤ ∑ ω, (f1 ω + f2 ω) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ => add_nonneg (hf1n ω) (hf2n ω)
    _ = ∑ ω, f1 ω + ∑ ω, f2 ω := Finset.sum_add_distrib
    _ ≤ 8 * (C1 * p) ^ p * N + ((48 / cS z.P) ^ 3 * p) ^ p * N := by rw [hsum1]; linarith
    _ = _ := by rw [card_T]; ring

end Horizon

end

end Anderson3D.MomRun.ThmA
