import Anderson3D.GapASchedCuts2
import Anderson3D.GapLocClear

/-!
# Part A: `CutBd` for the stored run of the concrete schedule, and the ranges of its resets

* `decBound_log`: `log (Mc + 1) ≤ C (1 + z)²` for the clearing anchors; the constant depends on an upper
  bound of `heatEntryCin P` only.
* `stdRun_cutBd`: **`CutBd` for `schedRunLoc … (stdStored …)`** with the logarithms of its four counts; the
  constant and the threshold are chosen before the parameters, the horizon and the sample.
* `stdStored_reach`: the resets of `stdStored` read within `t_{s+1}^-5`; `stdStored_reach_half`: within
  `t_{s+1}^-10 / 2`.
-/

namespace Anderson3D.GapA.Sched

open Set
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapA.Exec Anderson3D.GapLoc Anderson3D.GapBIn Anderson3D.AdaptiveHeat Anderson3D.HeatExec
open AndersonTools

noncomputable section

/-- **Logarithm of the count at a clearing anchor**, uniform in the parameters. -/
theorem decBound_log {Cin : ℝ} (hCin : 1 ≤ Cin) : ∃ C t₀ : ℝ, 0 ≤ C ∧ 0 < t₀ ∧
    ∀ (P : ScaleParams) (H : HorizonConfig P) (s : ℕ), heatEntryCin P ≤ Cin → H.clock (s + 1) ≤ t₀ →
      Real.log ((decBound P H s + 1 : ℕ) : ℝ) ≤ C * (1 + H.zClock (s + 1)) ^ 2 := by
  obtain ⟨C, t₀, hC, ht₀, ht₁, h⟩ := heat_tree_schedule_and_address_count hCin
  refine ⟨2 * C + 5, t₀, by linarith, ht₀, fun P H s hP hs => ?_⟩
  have hb := (h _ (H.clock_pos (s + 1)) hs).2
  have hz := zClock_nonneg P H (s + 1)
  change _ ≤ Real.exp (C * (1 + H.zClock (s + 1)) ^ 2) at hb
  unfold decBound
  change Real.log ((((Nat.ceil (heatEntryCin P * H.clock (s + 1) ^ (-6040 : ℝ)) + 1) * 2 +
    (Nat.ceil (heatEntryCin P * H.clock (s + 1) ^ (-6040 : ℝ)) + 1) *
      (Nat.ceil (4 * H.clock (s + 1) ^ (-80 : ℝ)) + 1) ^
        (Nat.ceil (4 * (1 + H.zClock (s + 1))) + 4) *
      ((Nat.ceil (4 * H.clock (s + 1) ^ (-80 : ℝ)) + 1) * 2)) + 1 : ℕ) : ℝ) ≤ _
  set I₀ := Nat.ceil (heatEntryCin P * H.clock (s + 1) ^ (-6040 : ℝ)) + 1 with hI₀
  set I := Nat.ceil (Cin * H.clock (s + 1) ^ (-6040 : ℝ)) + 1 with hI
  set M := Nat.ceil (4 * H.clock (s + 1) ^ (-80 : ℝ)) + 1 with hM
  set J := Nat.ceil (4 * (1 + H.zClock (s + 1))) + 4 with hJ
  set z := H.zClock (s + 1)
  have hII : I₀ ≤ I := Nat.succ_le_succ (Nat.ceil_mono
    (mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg (H.clock_pos _).le _)))
  have hI1 : 1 ≤ I := by omega
  have hM1 : 1 ≤ M := by omega
  have hMJ : M ≤ M ^ J := Nat.le_self_pow (by omega) M
  have hA1 : 1 ≤ I * M ^ J := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h1 : I ≤ I * M ^ J := Nat.le_mul_of_pos_right _ (by positivity)
  have h2 : M ≤ I * M ^ J := hMJ.trans (Nat.le_mul_of_pos_left _ (by omega))
  have h3 : I * 2 + I * M ^ J * (M * 2) + 1 ≤ 5 * (I * M ^ J) ^ 2 := by nlinarith
  have h0 : I₀ * 2 + I₀ * M ^ J * (M * 2) + 1 ≤ I * 2 + I * M ^ J * (M * 2) + 1 := by gcongr
  have h4 : ((I₀ * 2 + I₀ * M ^ J * (M * 2) + 1 : ℕ) : ℝ) ≤ 5 * ((I * M ^ J : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast h0.trans h3
  have h5 : ((I * M ^ J : ℕ) : ℝ) ^ 2 ≤ Real.exp (C * (1 + z) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2
  have h6 : (5 : ℝ) ≤ Real.exp (5 * (1 + z) ^ 2) := by
    have := Real.add_one_le_exp (5 * (1 + z) ^ 2)
    nlinarith
  rw [Real.log_le_iff_le_exp (by exact_mod_cast Nat.succ_pos _)]
  refine h4.trans ?_
  calc 5 * ((I * M ^ J : ℕ) : ℝ) ^ 2 ≤ Real.exp (5 * (1 + z) ^ 2) * Real.exp (C * (1 + z) ^ 2) ^ 2 :=
        mul_le_mul h6 h5 (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((2 * C + 5) * (1 + z) ^ 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring

/-! ## The counts of the concrete run -/

/-- Cuts of the second reset, indexed by the clock: no cut at clock `0`. -/
def resetCutBd2 {P : ScaleParams} (H : HorizonConfig P) (D c_r : ℝ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else resetCutBd D c_r (H.clock n)

section Run

variable {P : ScaleParams} {H : HorizonConfig P} {I : SchedInp P H}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type}
  [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}

/-- **`CutBd` for the stored run of the concrete schedule**, without further input. -/
theorem stdRun_cutBd (F : SeedFam P_priv I privSite) (A_pass : ℝ) (B0 : ℕ) (C c_r D₁ D₂ : ℝ)
    (S0 : Stage0StartData P H) :
    CutBd (schedRunLoc F A_pass B0 C (stdStored I c_r D₁ D₂) S0)
      (tileCutBd I fun s => resetK c_r (H.clock s.val))
      (fun s => resetCutBd D₁ c_r (H.clock (s.val + 1))) (fun s => decBound P H s.val)
      (resetCutBd2 H D₂ c_r) where
  tile := schedTsub_card_le _ fun s => pow_pos (H.clock_pos _) _
  r1 := fun s x r _ => resetCuts_card H.κ D₁ c_r (st := recEnv (H.clock (s.val + 1)) 0 r) (H.clock_pos _) x
  cl := fun s x ω r K => clearLoc_count B0 C s x ω r K
  r2 := fun s x r _ => by
    rw [resetCutBd2, ite_eq_right (Nat.succ_ne_zero _)]
    exact resetCuts_card H.κ D₂ c_r (st := recEnv (H.clock (s.val + 1)) 0 r) (H.clock_pos _) x

end Run

/-- **Logarithms of the four counts of `stdRun_cutBd`**, with one constant.  `C` and `t₀` depend on `B`,
`c_r`, `D₁`, `D₂` and on an upper bound of `heatEntryCin P` only. -/
theorem stdRun_cutBd_log (B : ℕ) {c_r D₁ D₂ Cin : ℝ} (hc : 0 < c_r) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hCin : 1 ≤ Cin) :
    ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P) (I : SchedInp P H), I.B = B →
      heatEntryCin P ≤ Cin → H.clock 0 ≤ t₀ →
        (∀ s : Fin H.m, Real.log ((tileCutBd I (fun s => resetK c_r (H.clock s.val)) s + 1 : ℕ) : ℝ) ≤
          C * (1 + H.zClock (s.val + 1))) ∧
        (∀ n, Real.log ((resetCutBd D₁ c_r (H.clock n) + 1 : ℕ) : ℝ) ≤ C * (1 + H.zClock n)) ∧
        (∀ s, Real.log ((decBound P H s + 1 : ℕ) : ℝ) ≤ C * (1 + H.zClock (s + 1)) ^ 2) ∧
        ∀ n, Real.log ((resetCutBd2 H D₂ c_r n + 1 : ℕ) : ℝ) ≤ C * (1 + H.zClock n) := by
  obtain ⟨t₁, ht₁, -, h1⟩ := resetNb_reach D₁ hD₁
  obtain ⟨t₂, ht₂, -, h2⟩ := resetNb_reach D₂ hD₂
  obtain ⟨C₃, t₃, -, ht₃, h3⟩ := decBound_log hCin
  have hk : 1 ≤ 12 / c_r + 1 := by have := div_pos (by norm_num : (0 : ℝ) < 12) hc; linarith
  obtain ⟨C, hCd⟩ : ∃ C, C = max (max (max (tileCutC B (12 / c_r + 1) 6001) (resetCutC c_r)) C₃) 1 := ⟨_, rfl⟩
  have e1 : tileCutC B (12 / c_r + 1) 6001 ≤ C := by
    rw [hCd]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have e2 : resetCutC c_r ≤ C := by
    rw [hCd]; exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have e3 : C₃ ≤ C := by rw [hCd]; exact (le_max_right _ _).trans (le_max_left _ _)
  have e4 : 0 < C := by rw [hCd]; exact lt_max_of_lt_right one_pos
  refine ⟨C, min (min t₁ t₂) t₃, e4, lt_min (lt_min ht₁ ht₂) ht₃, fun P H I hB hP ht => ?_⟩
  subst hB
  have hz : ∀ n, 0 ≤ 1 + H.zClock n := fun n => by have := zClock_nonneg P H n; linarith
  have hcl : ∀ n, H.clock n ≤ min (min t₁ t₂) t₃ := fun n => (sched_clock_anti H (Nat.zero_le n)).trans ht
  refine ⟨fun s => ?_, fun n => ?_, fun s => ?_, fun n => ?_⟩
  · exact (schedTsub_log I (fun s => resetK c_r (H.clock s.val)) hk (by norm_num)
      (fun s => resetK_le hc (H.clock_pos _) (H.clock_le_one _)) s).trans (mul_le_mul_of_nonneg_right e1 (hz _))
  · exact (resetCuts_log H hc n (h1 _ (H.clock_pos _) ((hcl n).trans
      ((min_le_left _ _).trans (min_le_left _ _))))).trans (mul_le_mul_of_nonneg_right e2 (hz _))
  · exact (h3 P H s hP ((hcl _).trans (min_le_right _ _))).trans
      (mul_le_mul_of_nonneg_right e3 (sq_nonneg _))
  · unfold resetCutBd2
    split_ifs with hn
    · rw [zero_add, Nat.cast_one, Real.log_one]; exact mul_nonneg e4.le (hz n)
    · exact (resetCuts_log H hc n (h2 _ (H.clock_pos _) ((hcl n).trans
        ((min_le_left _ _).trans (min_le_right _ _))))).trans (mul_le_mul_of_nonneg_right e2 (hz _))

/-! ## Ranges of the resets -/

/-- **Both resets of `stdStored` read within `t_{s+1}^-5`.** -/
theorem stdStored_reach {c_r D₁ D₂ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P) (I : SchedInp P H), H.clock 0 ≤ t₀ →
      (∀ s x, ∀ y ∈ ((stdStored I c_r D₁ D₂).reset1 s).Nb x,
        (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-5 : ℝ)) ∧
      ∀ s x, ∀ y ∈ ((stdStored I c_r D₁ D₂).reset2 s).Nb x,
        (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-5 : ℝ) := by
  obtain ⟨t₁, ht₁, -, h1⟩ := resetNb_reach D₁ hD₁
  obtain ⟨t₂, ht₂, -, h2⟩ := resetNb_reach D₂ hD₂
  refine ⟨min t₁ t₂, lt_min ht₁ ht₂, fun P H I ht => ?_⟩
  have hcl : ∀ n, H.clock n ≤ min t₁ t₂ := fun n => (sched_clock_anti H (Nat.zero_le n)).trans ht
  have hp : ∀ n, ((H.clock n)⁻¹) ^ 5 = (H.clock n) ^ (-5 : ℝ) := fun n => by
    rw [Real.rpow_neg (H.clock_pos n).le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
  refine ⟨fun s x y hy => ?_, fun s x y hy => ?_⟩
  · have h := h1 _ (H.clock_pos (s.val + 1)) ((hcl _).trans (min_le_left _ _))
    rw [hp] at h
    exact (Nat.cast_le.mpr (mem_l1B.1 hy)).trans h
  · have h := h2 _ (H.clock_pos (s.val + 1)) ((hcl _).trans (min_le_right _ _))
    rw [hp] at h
    exact (Nat.cast_le.mpr (mem_l1B.1 hy)).trans h

/-- **Both resets of `stdStored` read within `t_{s+1}^-10 / 2`.** -/
theorem stdStored_reach_half {c_r D₁ D₂ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P) (I : SchedInp P H), H.clock 0 ≤ t₀ →
      (∀ s x, ∀ y ∈ ((stdStored I c_r D₁ D₂).reset1 s).Nb x,
        (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ 1 / 2 * (H.clock (s.val + 1)) ^ (-10 : ℝ)) ∧
      ∀ s x, ∀ y ∈ ((stdStored I c_r D₁ D₂).reset2 s).Nb x,
        (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ 1 / 2 * (H.clock (s.val + 1)) ^ (-10 : ℝ) := by
  obtain ⟨t₀, ht₀, h⟩ := stdStored_reach (c_r := c_r) hD₁ hD₂
  refine ⟨min t₀ (1 / 2), lt_min ht₀ (by norm_num), fun P H I ht => ?_⟩
  obtain ⟨h1, h2⟩ := h P H I (ht.trans (min_le_left _ _))
  have hp : ∀ n, (H.clock n) ^ (-5 : ℝ) ≤ 1 / 2 * (H.clock n) ^ (-10 : ℝ) := fun n => by
    have ht0 := H.clock_pos n
    have hn : H.clock n ≤ 1 / 2 := ((sched_clock_anti H (Nat.zero_le n)).trans ht).trans (min_le_right _ _)
    have e : (H.clock n) ^ (-10 : ℝ) = (H.clock n) ^ (-5 : ℝ) * (H.clock n) ^ (-5 : ℝ) := by
      rw [← Real.rpow_add ht0]; norm_num
    have h5 : 2 ≤ (H.clock n) ^ (-5 : ℝ) := by
      have e1 : (H.clock n) ^ (-1 : ℝ) ≤ (H.clock n) ^ (-5 : ℝ) := clock_rpow_le H n (by norm_num)
      rw [Real.rpow_neg_one] at e1
      refine le_trans ?_ e1
      rw [le_inv_comm₀ (by norm_num) ht0]; linarith
    rw [e]; nlinarith
  exact ⟨fun s x y hy => (h1 s x y hy).trans (hp _), fun s x y hy => (h2 s x y hy).trans (hp _)⟩

end

end Anderson3D.GapA.Sched
