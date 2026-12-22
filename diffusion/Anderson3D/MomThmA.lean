import Anderson3D.MomThmAHor

/-!
# Theorem A from GroupInput (step 18)

Moment proof, step 18: **`theoremA_of_groupInput`**, `GroupInput R → TheoremA R` for every `R : Rows k`, with the event
`Num(E)` of inner failures.

The constants. `σ₁` is the minimum of the `σ₁` of `GroupInput`, of the bound for the first clock in `Rows.exists_good`, and of the bound
of the horizons. `CA = 9 max C₁ C₃`, with `C₁ = A₀ K_f max 1 K_s (1 + 2 / σ ^ 2)` (`A₀` from `GroupInput`, before `K₀` and `δ`) and
`C₃ = (48 / c_S) ^ 3`. `S₀` is chosen after `K₀`, `δ` and the constant `c` of `GroupInput`, by `ev_poly_exp` and three explicit bounds.

At one horizon: the group size `K` is the least with `(p S) ^ 40 < q ^ (-(K + 1))`, so `q ^ (-K) ≤ (p S) ^ 40` (the condition of
`GroupInput`) and `q ^ K (p S) ^ 40 < 4 / 3`. The finite set of energies is the set of `GroupInput` together with all cuts of the run and
`offU`. A reach `r` below `t ^ (-1/12)` is replaced by `max r ⌈t ^ (-1/12)⌉`, which only enlarges the sum (`badEv_anti`).
-/

set_option linter.unusedSectionVars false

namespace Anderson3D.MomRun.ThmA

open scoped BigOperators
open Finset Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.GapC Anderson3D.Msd
open AndersonTools
open Anderson3D.Multiscale
open Anderson3D.Multiscale.MasterRepair (coreOfRun)
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry Anderson3D.AugSweep Anderson3D.Buf0
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open Anderson3D.FullAssemblyRepaired (bandP)
open Anderson3D.Stage0Discharge

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

set_option maxHeartbeats 12000000 in
/-- **Step 18: Theorem A from Proposition 5 along the run.** -/
theorem theoremA_of_groupInput (R : Rows k) (hG : GroupInput R) : TheoremA R := by
  obtain ⟨σG, hσG, hG⟩ := hG
  obtain ⟨t₀g, Cg, ht₀g, -, hgood⟩ := Rows.exists_good R
  have hσe := k.hσ_pos
  have hst := stage0SigmaThresh_pos ha hab hb
  refine ⟨min (min σG (Real.sqrt t₀g / 2)) (min k.σ_exec (stage0SigmaThresh a b)),
    lt_min (lt_min hσG (by positivity)) (lt_min hσe hst), fun σ hσ0 hσ1 => ?_⟩
  have hσG' : σ < σG := lt_of_lt_of_le hσ1 ((min_le_left _ _).trans (min_le_left _ _))
  have hσt : σ < Real.sqrt t₀g / 2 := lt_of_lt_of_le hσ1 ((min_le_left _ _).trans (min_le_right _ _))
  have hσlt : σ < min k.σ_exec (stage0SigmaThresh a b) := lt_of_lt_of_le hσ1 (min_le_right _ _)
  set Pσ := bandP ha hab hb k.q k.hq_lo k.hq_lt1 4096 (by norm_num) k.σ_exec σ hσ0 hσlt with hPσ
  obtain ⟨A₀, hA₀, hG⟩ := hG σ hσ0 hσG'
  have hKf1 : 1 ≤ Kf Pσ := Kf_one Pσ
  have hcS := (cS_spec Pσ).1
  set C1 := A₀ * Kf Pσ * max 1 (Ks Pσ) * (1 + 2 / σ ^ 2) with hC1
  set C3 := (48 / cS Pσ) ^ 3 with hC3
  have hC1_1 : 1 ≤ C1 := by
    have hD : 1 ≤ 1 + 2 / σ ^ 2 := by have : 0 ≤ 2 / σ ^ 2 := by positivity
                                      linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hA₀ hKf1) (le_max_left _ _)) hD
  have hC3_0 : 0 ≤ C3 := by positivity
  refine ⟨9 * max C1 C3, by have := le_max_left C1 C3; linarith, fun K₀ δ hK₀ hδ0 hδ1 => ?_⟩
  obtain ⟨c, S₀G, hc, hG⟩ := hG K₀ δ hK₀ hδ0 hδ1
  obtain ⟨S₀L, hL⟩ := length_le_side (k := k) hσ0 (by norm_num : (0 : ℝ) < 1 / 2)
  -- the constants of the threshold
  set q := Pσ.q with hq_def
  have hq0 : 0 < q := Pσ.hq0
  have hq1 : q < 1 := Pσ.hq_lt1
  have hq_lo : 3 / 4 < q := Pσ.hq_lo
  set ℓ := -Real.log q with hℓ_def
  have hℓ : 0 < ℓ := neg_pos.2 (Real.log_neg hq0 hq1)
  set Cr := Pσ.C_r with hCr_def
  set C0 := 8788 * Real.exp (Pσ.C_met / 12) with hC0_def
  have hC0 : 0 < C0 := by positivity
  set cσ := min (σ ^ 2) (3 / 4) with hcσ_def
  have hcσ : 0 < cσ := lt_min (by positivity) (by norm_num)
  have hcf : 0 < k.KS.c_fail := k.KS.hc_pos
  have hγf : 0 < k.KS.γ_fail := k.KS.hγ_pos
  set W := 4 ^ 8 * 1089 ^ 8 * (4 / 3) * (A₀ * Kf Pσ) ^ 8 + 1 with hW_def
  set V := (61 + 5 * K₀ + |Real.log (64 * C0 / ℓ)|) / (k.KS.c_fail * k.KS.γ_fail ^ 3 / (6 * 10 ^ 6)) with hV_def
  have ev : ∀ᶠ S in atTop, 1 ≤ S ∧ S₀G ≤ S ∧ S₀L ≤ S ∧ W ≤ S ∧ V ≤ S ∧
      4 * S ^ 0 * Real.exp (-(c * S)) ≤ 1 ∧
      1000 * S ^ 0 * Real.exp (-(1 / 100 * S)) ≤ 1 ∧
      Cr ^ 2 * S ^ 0 * Real.exp (-(1 / 100 * S)) ≤ 1 ∧
      2 * Cr ^ 2 * K₀ ^ 40 * S ^ 80 * Real.exp (-(1 / 100 * S)) ≤ 1 ∧
      K₀ ^ 1640 / cσ ^ 41 * S ^ 3280 * Real.exp (-(59 / 100 * S)) ≤ 1 :=
    (eventually_ge_atTop 1).and ((eventually_ge_atTop S₀G).and ((eventually_ge_atTop S₀L).and
      ((eventually_ge_atTop W).and ((eventually_ge_atTop V).and ((ev_poly_exp 4 c 0 hc).and
      ((ev_poly_exp 1000 _ 0 (by norm_num)).and ((ev_poly_exp _ _ 0 (by norm_num)).and
      ((ev_poly_exp _ _ 80 (by norm_num)).and (ev_poly_exp _ _ 3280 (by norm_num))))))))))
  obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨S₀, fun z hzσ hLz hSz j₀ hj₀ => ?_⟩
  obtain ⟨hS1, hSG, hSL, hSW, hSV, e4, e5, e6, e7, e9⟩ := hS₀ (Sz z) hSz
  have hPz : z.P = Pσ := P_eq z hzσ hσ0 hσlt
  have hqz : z.P.q = q := by rw [hPz]
  have hCrz : z.P.C_r = Cr := by rw [hPz]
  have hC0z : 8788 * Real.exp (z.P.C_met / 12) = C0 := by rw [hPz]
  have hKfz : Kf z.P = Kf Pσ := by rw [hPz]
  have hKsz : Ks z.P = Ks Pσ := by rw [hPz]
  have hcSz : cS z.P = cS Pσ := by rw [hPz]
  obtain ⟨FG, hFG, hG⟩ := hG z hzσ hLz hSG j₀ hj₀
  set Fc : Set ℝ := ⋃ ω : z.Om, ⋃ n : Fin (z.H.m + 1), ((runR R z ω n.val (Nat.lt_succ_iff.1 n.isLt)).cuts : Set ℝ)
    with hFc_def
  have hFc : Fc.Finite := Set.finite_iUnion fun ω => Set.finite_iUnion fun n => Finset.finite_toSet _
  refine ⟨FG ∪ Fc ∪ (offU R z : Set ℝ), (hFG.union hFc).union (Finset.finite_toSet _), ?_⟩
  intro E hE hEF p hpe hp4 hpK r
  have hEG : E ∉ FG := fun h => hEF (Set.mem_union_left _ (Set.mem_union_left _ h))
  have hcuts : ∀ ω n (hn : n ≤ z.H.m), E ∉ ((runR R z ω n hn).cuts : Set ℝ) := fun ω n hn h =>
    hEF (Set.mem_union_left _ (Set.mem_union_right _
      (Set.mem_iUnion.2 ⟨ω, Set.mem_iUnion.2 ⟨⟨n, Nat.lt_succ_of_le hn⟩, h⟩⟩)))
  have hoff : E ∉ offU R z := fun h => hEF (Set.mem_union_right _ h)
  obtain ⟨h, hh⟩ := hpe
  have hph : p = 2 * h := by omega
  have hp1 : 1 ≤ p := by omega
  have hpR : (4 : ℝ) ≤ p := by exact_mod_cast hp4
  -- the size of `S`
  have hS0 : 0 < Sz z := by linarith
  have hSδ : Sz z ^ (1 - δ) ≤ Sz z := by
    calc Sz z ^ (1 - δ) ≤ Sz z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by linarith)
      _ = Sz z := Real.rpow_one _
  have hpS : (p : ℝ) ≤ K₀ * Sz z := hpK.trans (mul_le_mul_of_nonneg_left hSδ hK₀.le)
  have hu1 : 1 ≤ (p : ℝ) * Sz z := by nlinarith
  have hu2 : (p : ℝ) * Sz z ≤ K₀ * Sz z ^ 2 := by nlinarith
  have hu40 : ((p : ℝ) * Sz z) ^ 40 ≤ (K₀ * Sz z ^ 2) ^ 40 := pow_le_pow_left₀ (by positivity) hu2 40
  have hcm : z.H.clock z.H.m = Real.exp (-Sz z) := clock_eq_exp z
  have he : (z.H.clock z.H.m) ^ (1 / 100 : ℝ) = Real.exp (-(1 / 100 * Sz z)) := clock_rpow z _
  -- the group size
  have hq1' : 1 < q⁻¹ := by rw [inv_eq_one_div, one_lt_div hq0]; exact hq1
  have hq43 : q⁻¹ < 4 / 3 := by rw [inv_eq_one_div, div_lt_iff₀ hq0]; linarith
  have hKex : ∃ K : ℕ, ((p : ℝ) * Sz z) ^ 40 < (q⁻¹) ^ (K + 1) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (((p : ℝ) * Sz z) ^ 40) hq1'
    exact ⟨n, lt_of_lt_of_le hn (pow_le_pow_right₀ hq1'.le (Nat.le_succ n))⟩
  classical
  set K := Nat.find hKex with hK_def
  have hKspec : ((p : ℝ) * Sz z) ^ 40 < (q⁻¹) ^ (K + 1) := Nat.find_spec hKex
  have hu40' : (1 : ℝ) ≤ ((p : ℝ) * Sz z) ^ 40 := one_le_pow₀ hu1
  have hK1 : 1 ≤ K := by
    by_contra hK0
    have hK0' : K = 0 := by omega
    rw [hK0', zero_add, _root_.pow_one] at hKspec
    have : (4 : ℝ) ≤ ((p : ℝ) * Sz z) ^ 40 := by
      have h4 : (4 : ℝ) ≤ (p : ℝ) * Sz z := by nlinarith
      exact h4.trans (le_self_pow₀ hu1 (by norm_num))
    linarith
  have hKmin : (q⁻¹) ^ K ≤ ((p : ℝ) * Sz z) ^ 40 := by
    have := Nat.find_min hKex (show K - 1 < K by omega)
    rw [show K - 1 + 1 = K by omega] at this
    exact not_lt.1 this
  have hqKp : 0 < q ^ K := pow_pos hq0 K
  have hqK1 : 1 ≤ ((p : ℝ) * Sz z) ^ 40 * q ^ K := by
    have := mul_le_mul_of_nonneg_right hKmin hqKp.le
    rwa [inv_pow, inv_mul_cancel₀ hqKp.ne'] at this
  have hqK3 : q ^ K * ((p : ℝ) * Sz z) ^ 40 ≤ 4 / 3 := by
    have e : q ^ K * (q⁻¹) ^ (K + 1) = q⁻¹ := by
      rw [pow_succ, inv_pow, ← mul_assoc, mul_inv_cancel₀ hqKp.ne', one_mul]
    have := mul_lt_mul_of_pos_left hKspec hqKp
    rw [e] at this
    linarith
  set β := (q ^ K) ^ ((1 : ℝ) / 8) with hβ_def
  have hβ0 : 0 < β := Real.rpow_pos_of_pos hqKp _
  have hβ8 : β ^ 8 = q ^ K := by
    rw [hβ_def, ← Real.rpow_natCast, ← Real.rpow_mul hqKp.le]; norm_num
  -- the good event at the reach `max r ⌈t ^ (-1/12)⌉`
  set r' := max r ⌈(z.H.clock z.H.m) ^ (-(1 / 12) : ℝ)⌉₊ with hr'_def
  have hr' : (z.H.clock z.H.m) ^ (-(1 / 12) : ℝ) ≤ r' :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hcl0 : z.H.clock 0 ≤ t₀g := by
    have h1 := Buf0.clock_zero_le z.H
    have h2 : z.P.σ = σ := by rw [← hzσ]; rfl
    have h3 : 0 ≤ Real.sqrt t₀g := Real.sqrt_nonneg _
    have h4 : Real.sqrt t₀g ^ 2 = t₀g := Real.sq_sqrt ht₀g.le
    rw [h2] at h1
    nlinarith
  obtain ⟨-, hgd⟩ := hgood z hcl0 hLz j₀ r' hj₀.1 hj₀.2.1 hr'
  have hgood' : ∀ ω ∉ badEv (coreOfRun (R.inp z) (R.geo z)) j₀ r', ∀ n (hn : n ≤ z.H.m), j₀ ≤ n →
      E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω n hn).cuts : Set ℝ) →
      ((repairedRun z.P z.H z.S0 (R.inp z) ω n hn).state E).pendingSet = ∅ :=
    fun ω hω n hn hjn hc => ((hgd ω hω).2.2 n hn hjn E hE hc).1
  -- the groups of `GroupInput`
  have hG' : ∀ n, j₀ ≤ n → n + K ≤ z.H.m →
      GroupStep (pr z) (stR R z E) (Al R z E j₀) z.H.clock (Rm z) p (A₀ ^ p) (Real.exp (-(c * Sz z))) n (n + K) := by
    intro n hn hnK
    refine hG E hE hEG p ⟨h, hh⟩ hp4 hpK n (n + K) hn (by omega) hnK ?_
    rw [clock_add z n K, hqz]
    have hn0 := (z.H.clock_pos n).le
    calc z.H.clock n = z.H.clock n * 1 := (mul_one _).symm
      _ ≤ z.H.clock n * (((p : ℝ) * Sz z) ^ 40 * q ^ K) := mul_le_mul_of_nonneg_left hqK1 hn0
      _ = ((p : ℝ) * Sz z) ^ 40 * (z.H.clock n * q ^ K) := by ring
  -- the numerical conditions
  have hε : Real.exp (-(c * Sz z)) ≤ 1 / 4 := by simp only [pow_zero, mul_one] at e4; linarith
  have hx : A₀ * Kf z.P * p * (((Nat.log 2 z.H.L + 1 : ℕ) : ℝ) + 1) ^ 2 * β ≤ 1 / 4 := by
    have hM : (((Nat.log 2 z.H.L + 1 : ℕ) : ℝ) + 1) ≤ 33 * Sz z := by
      have := log_le z hLz hS1
      push_cast; linarith
    refine x_le (by positivity) (by linarith) (by positivity) hM hS1 hβ0.le (by rw [hβ8]; exact hqK3) ?_
    rw [hKfz]; exact hSW
  have he1 : (z.H.clock z.H.m) ^ (1 / 100 : ℝ) ≤ 1 / 1000 := by
    rw [he]; simp only [pow_zero, mul_one] at e5; linarith
  have he3 : z.P.C_r ^ 2 * (z.H.clock z.H.m) ^ (1 / 100 : ℝ) ≤ 1 := by
    rw [he, hCrz]; simpa only [pow_zero, mul_one] using e6
  have he2 : 2 * (z.P.C_r ^ 2 * (z.H.clock z.H.m) ^ (1 / 100 : ℝ)) ≤ z.P.q ^ K := by
    rw [he, hCrz, hqz]
    set e := Real.exp (-(1 / 100 * Sz z))
    have he0 : 0 ≤ e := (Real.exp_pos _).le
    have h1 : 2 * (Cr ^ 2 * e) * ((p : ℝ) * Sz z) ^ 40 ≤ 1 := by
      have h2 : 2 * (Cr ^ 2 * e) * ((p : ℝ) * Sz z) ^ 40 ≤ 2 * (Cr ^ 2 * e) * (K₀ * Sz z ^ 2) ^ 40 :=
        mul_le_mul_of_nonneg_left hu40 (by positivity)
      have h3 : 2 * (Cr ^ 2 * e) * (K₀ * Sz z ^ 2) ^ 40 = 2 * Cr ^ 2 * K₀ ^ 40 * Sz z ^ 80 * e := by ring
      linarith
    have h4 : 0 ≤ 2 * (Cr ^ 2 * e) := by positivity
    have h5 := mul_le_mul_of_nonneg_left hqK1 h4
    calc 2 * (Cr ^ 2 * e) = 2 * (Cr ^ 2 * e) * 1 := (mul_one _).symm
      _ ≤ 2 * (Cr ^ 2 * e) * (((p : ℝ) * Sz z) ^ 40 * q ^ K) := h5
      _ = (2 * (Cr ^ 2 * e) * ((p : ℝ) * Sz z) ^ 40) * q ^ K := by ring
      _ ≤ 1 * q ^ K := mul_le_mul_of_nonneg_right h1 hqKp.le
      _ = q ^ K := one_mul _
  have hRL : ∀ n ≤ z.H.m, Real.sqrt (2 / (z.H.clock 0 * z.H.clock n)) ≤ z.H.L := by
    intro n hn
    have h1 := hL z hzσ hSL n hn
    have a1 := z.H.clock_pos 0
    have a2 := z.H.clock_pos n
    have e1 : 2 / (z.H.clock 0 * z.H.clock n) = (1 / 2 * z.H.clock 0 * z.H.clock n)⁻¹ := by field_simp
    rw [Real.sqrt_eq_rpow, e1, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    exact h1
  have hstart : z.H.clock z.H.m ≤ (z.H.clock j₀ * z.P.q ^ K) ^ 41 := by
    rw [hcm, hqz]
    refine start_of hcσ hK₀ hS0 ?_ e9
    have h1 := clock_start_ge z hj₀
    have hcz : min (z.σ ^ 2) (3 / 4) = cσ := by rw [hzσ]
    rw [hcz, he] at h1
    have h2 : 1 ≤ q ^ K * (K₀ * Sz z ^ 2) ^ 40 := by
      have := mul_le_mul_of_nonneg_left hu40 hqKp.le
      linarith
    have h3 := (z.H.clock_pos j₀).le
    calc cσ * Real.exp (-(1 / 100 * Sz z)) ≤ z.H.clock j₀ := h1
      _ = z.H.clock j₀ * 1 := (mul_one _).symm
      _ ≤ z.H.clock j₀ * (q ^ K * (K₀ * Sz z ^ 2) ^ 40) := mul_le_mul_of_nonneg_left h2 h3
      _ = z.H.clock j₀ * q ^ K * (K₀ * Sz z ^ 2) ^ 40 := by ring
  have hnum : (z.H.m : ℝ) * (z.H.L : ℝ) ^ 3 * (8788 * Real.exp (z.P.C_met / 12)) * ((z.H.clock z.H.m)⁻¹) ^ (5 * p) *
      Real.exp (-k.KS.c_fail * (z.H.clock j₀) ^ (-k.KS.γ_fail)) ≤ 1 := by
    rw [hC0z, hcm, ← Real.exp_neg, neg_neg]
    have hm : (z.H.m : ℝ) * ℓ ≤ Sz z := by
      have h1 : Real.exp (-Sz z) ≤ q ^ z.H.m := by
        rw [← hcm, ← hqz]
        unfold HorizonConfig.clock Replay.clockM
        have h2 : Replay.lambdaSq z.P.σ z.P.q z.H.m ≤ 1 := by
          have := z.H.ht0_le1
          unfold Replay.clockM at this
          rwa [pow_zero, mul_one] at this
        have h3 := pow_pos z.P.hq0 z.H.m
        nlinarith
      have h4 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp, Real.log_pow] at h4
      rw [hℓ_def]; linarith
    have hN : (z.H.L : ℝ) ^ 3 ≤ 64 * Real.exp (60 * Sz z) := by
      have h1 : (z.H.L : ℝ) ≤ 4 * Real.exp (20 * Sz z) := by
        refine hLz.trans (le_of_eq ?_)
        rw [clock_rpow]; congr 2; ring
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3
      have e3 : (4 * Real.exp (20 * Sz z)) ^ 3 = 64 * Real.exp (60 * Sz z) := by
        rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
      linarith
    have hT : Real.exp (k.KS.γ_fail * Sz z / 100) ≤ (z.H.clock j₀) ^ (-k.KS.γ_fail) := by
      have h1 : z.H.clock j₀ ≤ Real.exp (-(1 / 100 * Sz z)) := by rw [← he]; exact clock_late hj₀.2.1 le_rfl
      have h2 := Real.rpow_le_rpow_of_nonpos (z.H.clock_pos j₀) h1 (by linarith : -k.KS.γ_fail ≤ 0)
      refine le_trans (le_of_eq ?_) h2
      rw [← Real.exp_mul]; congr 1; ring
    exact num_of hℓ hm (by positivity) hN hC0 hpS hcf hγf hS1 hT hSV
  -- one horizon
  have hb := horizon_bound R z hE hcuts hoff hj₀ hgood' hph hp4 hK1 hA₀ hβ0 (by rw [hqz]; exact hβ8) hG' hε hx he1 he2 he3
    hRL hstart hnum
  have hsub : univ.filter (fun ω => ω ∉ badEv (coreOfRun (R.inp z) (R.geo z)) j₀ r) ⊆
      univ.filter (fun ω => ω ∉ badEv (coreOfRun (R.inp z) (R.geo z)) j₀ r') := by
    intro ω hω
    rw [Finset.mem_filter] at hω ⊢
    exact ⟨hω.1, fun h' => hω.2 (badEv_anti _ j₀ (le_max_left r _) h')⟩
  calc ∑ ω ∈ univ.filter (fun ω => ω ∉ badEv (coreOfRun (R.inp z) (R.geo z)) j₀ r),
        pr z ω * endMom (stR R z E z.H.m ω).activeSet (z.H.clock z.H.m) (stR R z E z.H.m ω).fullRes (dT z.H.L) p
      ≤ ∑ ω ∈ univ.filter (fun ω => ω ∉ badEv (coreOfRun (R.inp z) (R.geo z)) j₀ r'),
        pr z ω * endMom (stR R z E z.H.m ω).activeSet (z.H.clock z.H.m) (stR R z E z.H.m ω).fullRes (dT z.H.L) p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ =>
          mul_nonneg (pr_nn z ω) (endMom_nn _ (z.H.clock_pos _).le p)
    _ ≤ (8 * (A₀ * Kf z.P * max 1 (Ks z.P) * (1 + 2 / z.σ ^ 2) * p) ^ p + ((48 / cS z.P) ^ 3 * p) ^ p) *
        Fintype.card (Torus3D z.H.L) := hb
    _ = (8 * (C1 * p) ^ p + (C3 * p) ^ p) * Fintype.card (Torus3D z.H.L) := by
        rw [hKfz, hKsz, hcSz, show (1 + 2 / z.σ ^ 2 : ℝ) = 1 + 2 / σ ^ 2 by rw [hzσ]]
    _ ≤ (9 * max C1 C3 * p) ^ (9 * max C1 C3 * p) * Fintype.card (Torus3D z.H.L) :=
        mul_le_mul_of_nonneg_right (final_le hC1_1 hC3_0 hp1) (Nat.cast_nonneg _)

end

end Anderson3D.MomRun.ThmA
