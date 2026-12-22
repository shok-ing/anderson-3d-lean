import Anderson3D.MomLocPass
import Anderson3D.MsdTileStage
import Anderson3D.MomPassNum
import Anderson3D.MomEndsNum
import Anderson3D.VarStepSweep

/-!
# The input from steps 4 to 15 for the finished run

Moment proof, step 15 (Proposition 5 along the run).

* `fwd_nn`: the moment of the chain at a boundary is nonnegative.
* `RunIn.group`: a group of stages, from the inequality for each stage and the numbers.
* `cw_small`, `lin_small`: the constants `Cw p` and the number of stages against `exp (-c S)`.
* **`groupInput`**: `GroupInput R` for the rows of the finished run.
-/

namespace Anderson3D.MomRun

open scoped BigOperators Topology
open Finset Filter
open Anderson3D Anderson3D.StageState Anderson3D.GapC Anderson3D.Msd
open AndersonTools
open Anderson3D.Operator Anderson3D.OrdinaryTile Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapAL Anderson3D.GapAUniform
open Anderson3D.Multiscale Anderson3D.SweepReset Anderson3D.Stage0Discharge
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry Anderson3D.AugSweep Anderson3D.Buf0
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.GapALegal

noncomputable section

section Abs

/-- A contraction stays one with a smaller diagonal. -/
lemma con_sub {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ} {b b' v : V → ℝ} {η : ℝ}
    (h : Con (M * Matrix.diagonal b) v η) (hM : ∀ i j, 0 ≤ M i j) (h0 : ∀ i, 0 ≤ b' i) (h1 : ∀ i, b' i ≤ b i) :
    Con (M * Matrix.diagonal b') v η := by
  refine ⟨fun i j => ?_, h.v0, h.η0, fun i => (sum_le_sum fun j _ => ?_).trans (h.le i)⟩
  · rw [Matrix.mul_diagonal]; exact mul_nonneg (hM i j) (h0 j)
  · rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1 j) (hM i j)) (h.v0 j).le

/-- The moment of the chain is nonnegative. -/
lemma fwd_nn {L : ℕ} [NeZero L] (st : GlobalStageState L) (ht : 0 ≤ st.t) {av v : Torus3D L → ℝ} {α η R : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hav : ∀ i ∈ st.activeSet, ‖st.siteA i‖ ≤ av i) (hcon : Con (kerSt st * Matrix.diagonal (endB st av α)) v η)
    (hR : 0 < R) (p : ℕ) : 0 ≤ fwdSt st α R p := by
  have hq : 0 ≤ 1 - α := sub_nonneg.2 hα1
  have hM0 := kerSt_nn ht
  have e0 : pot (kerSt st) (fun x => (1 - α) * ‖st.siteA x‖ ^ 2) = pot (kerSt st) (endB st (fun i => ‖st.siteA i‖) α) :=
    pot_congr fun j => by
      by_cases hj : j ∈ st.activeSet
      · left; unfold endB; rw [ite_eq_left hj, mul_comm]
      · right; intro i; unfold kerSt; exact ite_eq_right fun h => hj h.2
  have hc : Con (kerSt st * Matrix.diagonal (endB st (fun i => ‖st.siteA i‖) α)) v η := by
    refine con_sub hcon hM0 (fun i => ?_) fun i => ?_
    · unfold endB; split_ifs
      · exact mul_nonneg (sq_nonneg _) hq
      · exact le_rfl
    · unfold endB; split_ifs with hi
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hav i hi) 2) hq
      · exact le_rfl
  unfold fwdSt
  rw [e0]
  exact mul_nonneg hα0 (sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (rho_nn hR p i j) (hc.pot_nn hM0 i j))

lemma sum_al {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (A : Finset Ω) (w f : Ω → ℝ) :
    ∑ ω, w ω * (if ω ∈ A then f ω else 0) = ∑ ω ∈ A, w ω * f ω := by
  simp only [mul_ite, mul_zero, sum_ite_mem, univ_inter]

/-- The arithmetic of a group. -/
lemma group_real {C₁ M' y0 y1 F M D e2 x A ε : ℝ} (hC : 1 ≤ C₁) (hD : 0 ≤ D) (hM : 0 ≤ M) (hF : 0 ≤ F) (hy0 : 0 ≤ y0)
    (hx0 : 0 ≤ x) (hx : 2 * x ≤ 1) (h1 : M' ≤ C₁ * y1) (h2 : y1 ≤ y0 + 2 * x * (y0 + D))
    (h3 : y0 ≤ C₁ * F + e2 * (M + D)) (hA : 2 * C₁ ^ 2 ≤ A) (hε : C₁ * (2 * e2 + 2 * x) ≤ ε) : M' ≤ A * F + ε * (M + D) := by
  have hC0 : 0 ≤ C₁ := by linarith
  have a1 : y1 ≤ 2 * y0 + 2 * x * D := by nlinarith [mul_le_mul_of_nonneg_right hx hy0]
  have a2 : 2 * x * D ≤ 2 * x * (M + D) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have a3 : y1 ≤ 2 * C₁ * F + (2 * e2 + 2 * x) * (M + D) := by linarith
  calc M' ≤ C₁ * (2 * C₁ * F + (2 * e2 + 2 * x) * (M + D)) := h1.trans (mul_le_mul_of_nonneg_left a3 hC0)
    _ = 2 * C₁ ^ 2 * F + C₁ * (2 * e2 + 2 * x) * (M + D) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hA hF) (mul_le_mul_of_nonneg_right hε (by linarith))

lemma cw_small (K₀ : ℝ) {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ S : ℝ in atTop, ∀ q : ℕ, (q : ℝ) ≤ K₀ * S ^ (1 - δ) → Cw q ≤ Real.exp (a * S) := by
  have h1 : Tendsto (fun S : ℝ => K₀ * Real.log 10 * S ^ (-δ)) atTop (𝓝 (K₀ * Real.log 10 * 0)) :=
    (tendsto_rpow_neg_atTop hδ).const_mul _
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_le_const (half_pos ha), ev_exp 6751 (half_pos ha), eventually_gt_atTop 0] with S h2 h3 hS q hq
  have hl : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have e1 : S ^ (1 - δ) = S ^ (-δ) * S := by
    rw [show (1 : ℝ) - δ = -δ + 1 by ring, Real.rpow_add hS, Real.rpow_one]
  have h4 : (q : ℝ) * Real.log 10 ≤ a / 2 * S := by
    calc _ ≤ K₀ * S ^ (1 - δ) * Real.log 10 := mul_le_mul_of_nonneg_right hq hl
      _ = K₀ * Real.log 10 * S ^ (-δ) * S := by rw [e1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 hS.le
  have h5 : (10 : ℝ) ^ q ≤ Real.exp (a / 2 * S) := by
    rw [← Real.exp_log (show (0 : ℝ) < 10 by norm_num), ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 h4
  have h6 : (6751 : ℝ) ≤ Real.exp (a / 2 * S) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h3
    exact h3
  calc Cw q = 6751 * 10 ^ q := rfl
    _ ≤ Real.exp (a / 2 * S) * Real.exp (a / 2 * S) := mul_le_mul h6 h5 (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma lin_small {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c) : ∀ᶠ S : ℝ in atTop, (2 + M * S) * Real.exp (-(c * S)) ≤ 1 := by
  filter_upwards [ev_exp (2 + M * (2 / c)) (half_pos hc), eventually_ge_atTop 0] with S h1 hS
  refine le_trans ?_ h1
  have h2 : S ≤ 2 / c * Real.exp (c / 2 * S) := by
    have := Real.add_one_le_exp (c / 2 * S)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
  have h3 : 1 ≤ Real.exp (c / 2 * S) := Real.one_le_exp (by positivity)
  have h4 : 2 + M * S ≤ (2 + M * (2 / c)) * Real.exp (c / 2 * S) := by
    have := mul_le_mul_of_nonneg_left h2 hM
    linarith
  calc _ ≤ (2 + M * (2 / c)) * Real.exp (c / 2 * S) * Real.exp (-(c * S)) := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The numbers of a group. -/
lemma group_num {S r N c₀ C₁ κ κ' e2 : ℝ} (hr : 0 ≤ r) (hS : 0 ≤ S) (hN0 : 0 ≤ N) (hN : N ≤ r * S) (hκ0 : 0 ≤ κ + 2 * κ') (h1 : κ ≤ Real.exp (-(c₀ * S)))
    (h2 : κ' ≤ Real.exp (-(c₀ * S))) (h3 : e2 ≤ Real.exp (-(c₀ * S))) (hc : 0 ≤ c₀) (hC : C₁ ≤ Real.exp (c₀ / 4 * S))
    (hC0 : 0 ≤ C₁) (h : (2 + 6 * r * S) * Real.exp (-(c₀ / 4 * S)) ≤ 1) :
    2 * (N * (κ + 2 * κ')) ≤ 1 ∧ C₁ * (2 * e2 + 2 * (N * (κ + 2 * κ'))) ≤ Real.exp (-(c₀ / 2 * S)) := by
  set x := Real.exp (-(c₀ * S)) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have a1 : N * (κ + 2 * κ') ≤ r * S * (3 * x) := mul_le_mul hN (by linarith) hκ0 (mul_nonneg hr hS)
  have hrs : 0 ≤ r * S := mul_nonneg hr hS
  have a2 : x ≤ Real.exp (-(c₀ / 4 * S)) := Real.exp_le_exp.2 (by nlinarith [mul_nonneg hc hS])
  have a3 : (2 + 6 * r * S) * x ≤ 1 := (mul_le_mul_of_nonneg_left a2 (by nlinarith)).trans h
  refine ⟨by nlinarith, ?_⟩
  have a4 : 2 * e2 + 2 * (N * (κ + 2 * κ')) ≤ (2 + 6 * r * S) * x := by nlinarith
  have e : x = Real.exp (-(c₀ / 4 * S)) * Real.exp (-(3 / 4 * c₀ * S)) := by rw [hx, ← Real.exp_add]; congr 1; ring
  have a5 : (2 + 6 * r * S) * x ≤ Real.exp (-(3 / 4 * c₀ * S)) := by
    rw [e, ← mul_assoc]; exact mul_le_of_le_one_left (Real.exp_pos _).le h
  calc _ ≤ C₁ * Real.exp (-(3 / 4 * c₀ * S)) := mul_le_mul_of_nonneg_left (a4.trans a5) hC0
    _ ≤ Real.exp (c₀ / 4 * S) * Real.exp (-(3 / 4 * c₀ * S)) := mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Abs

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {c : Consts4 ha hab hb}
variable {V : ViolRows c} {R : Rows c.k} {z : Hz c.k} {C E : ℝ}

/-- **A group of stages.** -/
theorem RunIn.group (hR : RunIn V R z C E) {j₀ n n' : ℕ} (hj₀ : j₀ ≤ n) (hnn : n < n') (hn'm : n' ≤ z.H.m) (hl : Late z n)
    {EQ : Type} [Fintype EQ] {Q : CutSys (Torus3D z.H.L) EQ} {S W κ κ' e2 A ε : ℝ} {p : ℕ}
    (SC : ∀ (s : ℕ) (hs : s + 1 ≤ z.H.m), n ≤ s → s < n' →
      StageK c z ⟨s, hs⟩ C (z.H.clock n' / z.H.clock s) κ p Q (Cw (p + 1)) (kerK z.P c.C_pre) S W)
    (hstep : ∀ s, n ≤ s → s < n' → YR R z Q E j₀ n' (s + 1) ≤ YR R z Q E j₀ n' s + (κ + 2 * κ') * (YR R z Q E j₀ n' s + (z.H.L : ℝ) ^ 3))
    (hκ0 : 0 ≤ κ + 2 * κ') (hN : 2 * (((n' - n : ℕ) : ℝ) * (κ + 2 * κ')) ≤ 1)
    (hend : endErr (Cw (p + 1)) (upP z.P / loP z.P) (z.H.clock n' / z.H.clock n / 4) (kerK z.P c.C_pre) (bmP z.P) (p + 1) *
      zeS c.k (z.H.clock n) ≤ e2) (he2 : 0 ≤ e2) (hK : 1 ≤ kerK z.P c.C_pre) (hL : 3 ≤ z.H.L)
    (hA : 2 * Cw (p + 1) ^ 2 ≤ A) (hε : Cw (p + 1) * (2 * e2 + 2 * (((n' - n : ℕ) : ℝ) * (κ + 2 * κ'))) ≤ ε) :
    GroupStep (pr z) (stR R z E) (Al R z E j₀) z.H.clock (Rm z) (p + 1) A ε n n' := by
  classical
  have hn : n + 1 ≤ z.H.m := (Nat.succ_le_of_lt hnn).trans hn'm
  have S0 := SC n hn le_rfl hnn
  have hR0 := S0.wt.R0
  have hC1 : 1 ≤ Cw (p + 1) := le_trans (by norm_num) (Cw_ge (p + 1)).1
  have hD0 : (0 : ℝ) ≤ (z.H.L : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg _) 3
  have hG := (std_run V R hR.hT z).1
  have ht : ∀ s, s ≤ z.H.m → ∀ ω, 0 ≤ (stR R z E s ω).t := fun s hs ω => by
    rw [stR_t V R z hR.hT hG hR.hE (hR.hoff _) hs ω]; exact (z.H.clock_pos s).le
  have hY : ∀ s, n ≤ s → s ≤ n' → 0 ≤ YR R z Q E j₀ n' s := fun s hs hs' => by
    unfold YR
    refine mul_nonneg (div_pos (z.H.clock_pos _) (z.H.clock_pos _)).le (sum_nonneg fun ω hω => mul_nonneg (pr_nn z ω) ?_)
    unfold obsR
    refine wsum_nn (tot_nn S0.wt.Qok) ?_
    rcases Nat.lt_or_ge s n' with h | h
    · have hs1 : s + 1 ≤ z.H.m := (Nat.succ_le_of_lt h).trans hn'm
      obtain ⟨⟨v, h1, -⟩, -⟩ := hR.start_data (hj₀.trans hs) hs1 (hl.mono hs) (SC s hs1 hs h) hω
      exact h1.pot_nn (kerSt_nn (ht s (Nat.le_of_succ_le hs1) ω))
    · have e : s = n' := le_antisymm hs' h
      subst e
      rw [div_self (z.H.clock_pos _).ne', endB_one, pot_zero]
      exact kerSt_nn (ht s hn'm ω)
  -- the stages
  have hgr := group_bound (n := n' - n) (y := fun k => YR R z Q E j₀ n' (n + k)) (ε := κ + 2 * κ') (D := (z.H.L : ℝ) ^ 3)
    (fun k hk => hY _ (Nat.le_add_right _ _) (by omega)) hD0 hκ0 (fun k hk => hstep (n + k) (Nat.le_add_right _ _) (by omega))
    (by have : 0 ≤ ((n' - n : ℕ) : ℝ) * (κ + 2 * κ') := mul_nonneg (Nat.cast_nonneg _) hκ0
        linarith)
  rw [Nat.add_sub_cancel' hnn.le, Nat.add_zero] at hgr
  -- the end
  have h1 : ∑ ω ∈ Al R z E j₀ n', pr z ω * momSt (stR R z E n' ω) (Rm z) (p + 1) ≤ Cw (p + 1) * YR R z Q E j₀ n' n' := by
    unfold YR
    rw [div_self (z.H.clock_pos _).ne', one_mul, mul_sum]
    refine sum_le_sum fun ω _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (end_mom _ (ht n' hn'm ω) _ S0.wt.low) (pr_nn z ω)
  -- the start
  have hβ1 : z.H.clock n' / z.H.clock n ≤ 1 := S0.βq.trans z.P.hq_lt1.le
  have hz0 := zeS_nonneg c.k (z.H.clock n)
  have hst : ∀ ω ∈ Al R z E j₀ n, 0 ≤ fwdSt (stR R z E n ω) (z.H.clock n' / z.H.clock n) (Rm z) (p + 1) ∧
      z.H.clock n' / z.H.clock n * obsR R z Q E (z.H.clock n' / z.H.clock n) n ω ≤
        Cw (p + 1) * fwdSt (stR R z E n ω) (z.H.clock n' / z.H.clock n) (Rm z) (p + 1) +
          e2 * (momSt (stR R z E n ω) (Rm z) (p + 1) + (z.H.L : ℝ) ^ 3) := fun ω hω => by
    obtain ⟨⟨v, h2, h3⟩, h4⟩ := hR.start_data hj₀ hn hl S0 hω
    have hav := fun i hi => hR.start_av (i := i) (Nat.le_of_succ_le hn) S0.ζ1 ω hi
    have ht0 := ht n (Nat.le_of_succ_le hn) ω
    refine ⟨fwd_nn _ ht0 S0.β0.le hβ1 (fun i hi => (hav i hi).1) h2 hR0 _, ?_⟩
    have h5 := start_fwd (bm := bmP z.P) hL (stR R z E n ω) ht0 S0.β0.le hβ1 hz0 S0.ζ1 (fun i hi => ⟨(hav i hi).1, (hav i hi).2.1⟩) h2
      (by linarith) (loP_pos z.P) (fun i => (h3 i).1) (fun i => (h3 i).2) (fun i hi => ?_) (sq_nonneg _) h4 hK hR0 (Cw_ge (p + 1)).2.2 S0.wt.Qok
    · refine h5.trans (add_le_add_right (mul_le_mul_of_nonneg_right hend (add_nonneg ?_ hD0)) _)
      exact wsum_nn (rho_nn hR0 _) (kerSt_nn ht0)
    · obtain ⟨b1, b2, b3⟩ := hav i hi
      have b0 := (norm_nonneg _).trans b1
      have b4 : avS c.k (z.H.clock n) (stR R z E n ω) i ≤ 2 * z.P.C_A :=
        b2.trans (mul_le_mul (by linarith [S0.ζ1]) b3 (norm_nonneg _) (by norm_num))
      calc _ ≤ avS c.k (z.H.clock n) (stR R z E n ω) i ^ 2 * 1 := mul_le_mul_of_nonneg_left (by linarith [S0.β0]) (sq_nonneg _)
        _ ≤ _ := by rw [mul_one]; exact pow_le_pow_left₀ b0 b4 2
  have hpA : ∑ ω ∈ Al R z E j₀ n, pr z ω ≤ 1 := by
    rw [← pr_sum z]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ => pr_nn z ω
  have h2 : YR R z Q E j₀ n' n ≤ Cw (p + 1) * ∑ ω ∈ Al R z E j₀ n, pr z ω * fwdSt (stR R z E n ω) (z.H.clock n' / z.H.clock n) (Rm z) (p + 1) +
      e2 * (∑ ω ∈ Al R z E j₀ n, pr z ω * momSt (stR R z E n ω) (Rm z) (p + 1) + (z.H.L : ℝ) ^ 3) := by
    have e1 : YR R z Q E j₀ n' n = ∑ ω ∈ Al R z E j₀ n, pr z ω * (z.H.clock n' / z.H.clock n * obsR R z Q E (z.H.clock n' / z.H.clock n) n ω) := by
      unfold YR; rw [mul_sum]; exact sum_congr rfl fun ω _ => by ring
    rw [e1]
    refine (sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (hst ω hω).2 (pr_nn z ω)).trans ?_
    have e2' : ∑ ω ∈ Al R z E j₀ n, pr z ω * (Cw (p + 1) * fwdSt (stR R z E n ω) (z.H.clock n' / z.H.clock n) (Rm z) (p + 1) +
          e2 * (momSt (stR R z E n ω) (Rm z) (p + 1) + (z.H.L : ℝ) ^ 3)) =
        Cw (p + 1) * ∑ ω ∈ Al R z E j₀ n, pr z ω * fwdSt (stR R z E n ω) (z.H.clock n' / z.H.clock n) (Rm z) (p + 1) +
          e2 * (∑ ω ∈ Al R z E j₀ n, pr z ω * momSt (stR R z E n ω) (Rm z) (p + 1) + (∑ ω ∈ Al R z E j₀ n, pr z ω) * (z.H.L : ℝ) ^ 3) := by
      rw [sum_mul, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun ω _ => by ring
    rw [e2']
    exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_of_le_one_left hD0 hpA) _) he2) _
  have key := group_real hC1 hD0
    (sum_nonneg fun ω _ => mul_nonneg (pr_nn z ω) (wsum_nn (rho_nn hR0 _) (kerSt_nn (ht n (Nat.le_of_succ_le hn) ω))))
    (sum_nonneg fun ω hω => mul_nonneg (pr_nn z ω) (hst ω hω).1) (hY n le_rfl hnn.le)
    (mul_nonneg (Nat.cast_nonneg _) hκ0) hN h1 hgr h2 hA hε
  unfold GroupStep
  rw [sum_al, sum_al, sum_al]
  exact key

/-- The value before a tile is nonnegative on the alive samples. -/
lemma RunIn.endX_nn (hR : RunIn V R z C E) {j₀ n : ℕ} (hj₀ : j₀ ≤ n) (hn : n + 1 ≤ z.H.m) (hl : Late z n) {EQ : Type} [Fintype EQ]
    {Q : CutSys (Torus3D z.H.L) EQ} {β S W C₁ K₂ κ : ℝ} {p : ℕ} (SC : StageK c z ⟨n, hn⟩ C β κ p Q C₁ K₂ S W) {ω : z.Om}
    (hω : ω ∈ Al R z E j₀ (n + 1)) :
    0 ≤ endX V R z Q E β n hn (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order.length ω := by
  have hω1 := Al_end V R z hR.hT hj₀ hn (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order.length hω
  obtain ⟨v, hv, -⟩ := (hR.sweep hj₀ hn hl SC).con_end hR.hC (by linarith [SC.β0]) (sched_pos z n hn) hω1
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩).order.length := ⟨_, rfl⟩
  rw [← hℓ] at hv ⊢
  unfold endX
  rw [stR_eq V R z hR.hT E (Nat.le_of_succ_le hn) ω]
  exact wsum_nn (tot_nn SC.wt.Qok) (hv.pot_nn fun i j => sqM_nn _ _)

/-- The number of stages. -/
lemma stages_le (z : Hz c.k) {n n' : ℕ} (hn'm : n' ≤ z.H.m) : ((n' - n : ℕ) : ℝ) ≤ (1 - c.k.q)⁻¹ * Sz z := by
  have hq0 : 0 < c.k.q := z.P.hq0
  have hq1 : c.k.q < 1 := z.P.hq_lt1
  have h1 : z.H.clock z.H.m ≤ c.k.q ^ z.H.m := by
    rw [clock_eq_mul z.H z.H.m]
    exact mul_le_of_le_one_left (pow_nonneg hq0.le _) (z.H.clock_le_one 0)
  have h2 : Real.exp (-(Sz z)) ≤ Real.exp (-((1 - c.k.q) * z.H.m)) := by
    have e1 : Real.exp (-(Sz z)) = z.H.clock z.H.m := by
      have := clock_rpow z 1
      rw [Real.rpow_one, one_mul] at this; exact this.symm
    rw [e1]
    refine h1.trans ?_
    have h3 : c.k.q ≤ Real.exp (-(1 - c.k.q)) := by have := Real.add_one_le_exp (-(1 - c.k.q)); linarith
    refine (pow_le_pow_left₀ hq0.le h3 _).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 := Real.exp_le_exp.1 h2
  have h4 : ((n' - n : ℕ) : ℝ) ≤ z.H.m := by exact_mod_cast (Nat.sub_le _ _).trans hn'm
  rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1 - c.k.q by linarith)
  linarith

/-- **`GroupInput` for the rows of the finished run.** -/
theorem groupInput {c : Consts4 ha hab hb} {N : ℕ} (h : VarStep.FullRows c N) (R : Rows c.k) (hT : ∀ z, R.T z = stdT c.k c.D z) :
    GroupInput R := by
  obtain ⟨C, hC, -, hF⟩ := h.tail
  have hCp : 1 ≤ c.C_pre := ((cPre3_ge_one ha hab hb c.k.hCH c.k.hCin).trans (cPre3_le_cPre4 ha hab hb _ _)).trans c.hC_pre
  have hcA := (refP c.k).hcA_pos
  set Cζ : ℝ := 4 * sitC (refP c.k) / (refP c.k).c_A with hCζ
  have hCζ0 : 0 ≤ Cζ := div_nonneg (mul_nonneg (by norm_num) (sitC_nonneg _)) hcA.le
  have hze : ∀ t, zeS c.k t = Cζ * Real.sqrt t := fun t => by unfold zeS; rw [hCζ]; ring
  have hq1 : c.k.q < 1 := c.k.hq_lt1
  refine ⟨1, one_pos, fun σ hσ _ => ⟨2 * 6751 ^ 2 * 100, by norm_num, fun K₀ δ _ hδ hδ1 => ?_⟩⟩
  obtain ⟨τ, hτ0, hτ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (stage_step (ha := ha) (hab := hab) (hb := hb) hC)
  obtain ⟨K, hK, hpass⟩ := exists_pass c hC
  obtain ⟨c₁, S₁, hc₁, -, hst⟩ := exists_stageC c.k (K₀ := K₀) hCp hCζ0 hC hδ hδ1
  obtain ⟨c₂, S₂, hc₂, hS₂, hpn⟩ := exists_passNum c.k (K₀ := K₀) hK (BK_one (c := c) hC) hδ hδ1
  obtain ⟨S₃, -, hen⟩ := exists_endNum c.k (K₀ := K₀) hCp hCζ0 hδ hδ1
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = min c₁ (min c₂ (1 / 400)) := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by rw [hc₀]; exact lt_min hc₁ (lt_min hc₂ (by norm_num))
  have k1 : c₀ ≤ c₁ := by rw [hc₀]; exact min_le_left _ _
  have k2 : c₀ ≤ c₂ := by rw [hc₀]; exact (min_le_right _ _).trans (min_le_left _ _)
  have k3 : c₀ ≤ 1 / 400 := by rw [hc₀]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hr0 : 0 ≤ (1 - c.k.q)⁻¹ := inv_nonneg.2 (by linarith)
  have hexp : ∀ {x : ℝ}, 0 < x → ∀ {e : ℝ}, 0 < e → ∀ᶠ S : ℝ in atTop, Real.exp (-(e * S)) < x := fun {x} hx {e} he => by
    filter_upwards [ev_exp (2 / x) he] with S hS
    rw [div_mul_eq_mul_div, div_le_one hx] at hS
    linarith [Real.exp_pos (-(e * S))]
  have ha0 : 0 < Freedman.aPar := by unfold Freedman.aPar; norm_num
  obtain ⟨S₄, hS₄⟩ := eventually_atTop.1 ((cw_small K₀ hδ (show 0 < c₀ / 4 by linarith)).and
    ((lin_small (M := 6 * (1 - c.k.q)⁻¹) (by linarith) (show 0 < c₀ / 4 by linarith)).and
      ((hexp hτ0 (show (0 : ℝ) < 1 / 100 by norm_num)).and ((hexp (show 0 < σ ^ 2 by positivity) (show (0 : ℝ) < 1 / 100 by norm_num)).and
        (hexp hσ (show (0 : ℝ) < 1 / 100 * Freedman.aPar by positivity))))))
  refine ⟨c₀ / 2, max (max S₁ S₂) (max S₃ S₄), by linarith, fun z hzσ hLz hS j₀ hj => ?_⟩
  have s1 : S₁ ≤ Sz z := ((le_max_left _ _).trans (le_max_left _ _)).trans hS
  have s2 : S₂ ≤ Sz z := ((le_max_right _ _).trans (le_max_left _ _)).trans hS
  have s3 : S₃ ≤ Sz z := ((le_max_left _ _).trans (le_max_right _ _)).trans hS
  have s4 : S₄ ≤ Sz z := ((le_max_right _ _).trans (le_max_right _ _)).trans hS
  have hS1 : 1 ≤ Sz z := hS₂.trans s2
  obtain ⟨n1, n2, n3, n4, n5⟩ := hS₄ _ s4
  have hV := h.viol
  refine ⟨excE hV z (std_run hV R hT z).1 (R.dag z), Finset.finite_toSet _, fun E hE hoff p' _ hp4 hpK n n' hjn hnn hn'm hclk => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, p' = p + 1 := ⟨p' - 1, by omega⟩
  have hR : RunIn hV R z C E := ⟨hT, h.slots, hC, hF, hE, fun _ => by simpa using hoff⟩
  have hzj : z.H.zClock z.H.m / 100 ≤ z.H.zClock j₀ := hj.2.1
  have hzc : ∀ s, j₀ ≤ s → Sz z / 100 ≤ z.H.zClock s := fun s hs => hj.2.1.trans (zClock_mono z.P z.H hs)
  have hl0 : Late z j₀ := by
    refine late_start z hzσ hzj ?_ ?_
    · rw [clock_rpow]; exact n4
    · rw [clock_rpow, ← Real.exp_mul]
      refine lt_of_le_of_lt (Real.exp_le_exp.2 (le_of_eq ?_)) n5
      ring
  have hcs : ∀ s, j₀ ≤ s → z.H.clock s ∈ Set.Ioo 0 τ := fun s hs =>
    ⟨z.H.clock_pos s, ((clock_late hzj hs).trans_eq (clock_rpow z _)).trans_lt n3⟩
  have hcl : ∀ s, n ≤ s → z.H.clock s ≤ (((p + 1 : ℕ) : ℝ) * Sz z) ^ 40 * z.H.clock n' := fun s hs =>
    (clock_anti z.P z.H hs).trans hclk
  obtain ⟨nq, Q, S, W, hSC⟩ := hst z (h.slots z) hLz s1 p hpK
  have SC : ∀ (s : ℕ) (hs : s + 1 ≤ z.H.m), n ≤ s → s < n' →
      StageK c z ⟨s, hs⟩ C (z.H.clock n' / z.H.clock s) (Real.exp (-(c₁ * Sz z))) p Q (Cw (p + 1)) (kerK z.P c.C_pre) S W := fun s hs h1 h2 => by
    have q := hSC ⟨s, hs⟩ n' h2 (hzc s (hjn.trans h1)) (hcl s h1) (aPass3 c.k.Cin) stageSign
    have e := hze (z.H.clock s)
    exact ⟨q.β0, q.βq, q.wt, fun i => by rw [e]; exact q.sm i, by rw [e]; exact q.ζ1, q.η0, by rw [e]; exact q.num, q.tst, q.drift, q.err⟩
  have hCw1 : 1 ≤ Cw (p + 1) := le_trans (by norm_num) (Cw_ge (p + 1)).1
  have hS0 : 0 ≤ Sz z := by linarith
  have mono : ∀ {x : ℝ}, c₀ ≤ x → Real.exp (-(x * Sz z)) ≤ Real.exp (-(c₀ * Sz z)) := fun hx =>
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hx hS0))
  have hκ0 : 0 ≤ Real.exp (-(c₁ * Sz z)) + 2 * Real.exp (-(c₂ * Sz z)) := by positivity
  obtain ⟨m1, m2⟩ := group_num (e2 := Real.exp (-(1 / 400 * Sz z))) hr0 hS0 (Nat.cast_nonneg (n' - n)) (stages_le z hn'm) hκ0 (mono k1) (mono k2)
    (mono k3) hc₀0.le (n1 (p + 1) hpK) (by linarith) n2
  -- one stage
  have hstep : ∀ s, n ≤ s → s < n' → YR R z Q E j₀ n' (s + 1) ≤ YR R z Q E j₀ n' s +
      (Real.exp (-(c₁ * Sz z)) + 2 * Real.exp (-(c₂ * Sz z))) * (YR R z Q E j₀ n' s + (z.H.L : ℝ) ^ 3) := fun s h1 h2 => by
    have hs : s + 1 ≤ z.H.m := (Nat.succ_le_of_lt h2).trans hn'm
    have hjs := hjn.trans h1
    have hls := hl0.mono hjs
    have hnum := hpn z s2 p hpK s n' h2.le (hzc s hjs) (hcl s h1)
    refine hτ (hcs s hjs) hV R hT h.slots hF z (std_run hV R hT z).1 hE hoff hjs hs hls rfl Q (SC s hs h1 h2) (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc₁.le hS0))) fun ω hω => ?_
    refine (hpass hR hjs hs h2 hn'm hls (fun s' hs' h3 h4 => SC s' hs' (h1.trans h3) h4)
      (hnum.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc₂.le hS0)))) ω hω).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hnum (add_nonneg ?_ (pow_nonneg (Nat.cast_nonneg _) 3))) _) z.P.hq0.le
    exact hR.endX_nn hjs hs hls (SC s hs h1 h2) hω
  have hL3 : 3 ≤ z.H.L := by
    have h1 : (3 : ℝ) ≤ z.H.L := by
      refine le_trans ?_ z.H.hL_ge_tm20
      change 3 ≤ (z.H.clock z.H.m) ^ (-20 : ℝ)
      rw [clock_rpow]
      have := Real.add_one_le_exp (-(-20 * Sz z))
      linarith
    exact_mod_cast h1
  refine hR.group hjn hnn hn'm (hl0.mono hjn) SC hstep hκ0 m1 ?_ (Real.exp_pos _).le (kerK_ge z.P hCp) hL3 ?_ m2
  · rw [hze]; exact hen z s3 p hpK n n' hnn.le (hzc n hjn) (hcl n le_rfl)
  · have e : 2 * Cw (p + 1) ^ 2 = 2 * 6751 ^ 2 * 100 ^ (p + 1) := by
      unfold Cw
      rw [mul_pow, ← pow_mul, mul_comm (p + 1) 2, pow_mul]; norm_num; ring
    rw [e, mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero p)) (by positivity)

end

end Anderson3D.MomRun
