import Anderson3D.GapASchedCuts
import Anderson3D.GapAExec2Dag
import Anderson3D.GapLocResetLoc
import Anderson3D.GapTransCuts

/-!
# Part A: the concrete stored data and the numbers of its cuts

* `schedTsub_eq_loc`: the tile cuts are `GapTrans.locTileCuts`.
* `stdStored I c_r D₁ D₂`: tile cuts and stored resets with levels of width `t ^ 6000`; `D₁`, `D₂` are the
  depth constants of the two resets.
* `stdStored_ok`: `StoredDataOK`, without further input.
* `resetCuts_card`, `resetCuts_log`: number of cuts of a stored reset.
* `stdStored_bounds`: the clauses `tile`, `r1`, `r2` of `CutBd` with `log (M + 1) ≤ C (1 + z_{s+1})`;
  `C` and the clock threshold depend on `B`, `c_r`, `D₁`, `D₂` only.
-/

namespace Anderson3D.GapA.Sched

open Set
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapA.Exec Anderson3D.GapLoc
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {I : SchedInp P H}

section Loc

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord] {PrivVal : PrivCoord → Type}
  [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}

/-- The tile cuts of the schedule are the cuts used by the tile transfer. -/
theorem schedTsub_eq_loc (F : SeedFam P_priv I privSite) (A_pass : ℝ) (Kg : Fin H.m → ℕ)
    (δg : Fin H.m → ℝ) (s : Fin H.m) (k : Fin (I.grid s).nT) (r : Torus3D H.L → SRec) (K : Set ℝ) :
    schedTsub I Kg δg s k r K = GapTrans.locTileCuts (sched F A_pass stageSign s) k (schedBox I s k)
      (fun i => (r i).site) (fun i => (r i).mass) (fun i => decide (0 < (r i).site.a)) (Kg s) (δg s) := rfl

end Loc

/-! ## The data -/

/-- **The concrete stored data**: `c_r` is a lower bound of the damping `Im r`. -/
def stdStored (I : SchedInp P H) (c_r D₁ D₂ : ℝ) : StoredData I where
  tsub := schedTsub I (fun s => resetK c_r (H.clock s.val)) fun s => (H.clock s.val) ^ (6000 : ℕ)
  reset1 := fun s => resetLoc H.L H.κ D₁ c_r (H.clock (s.val + 1))
  reset2 := fun s => resetLoc H.L H.κ D₂ c_r (H.clock (s.val + 1))

/-- **`StoredDataOK` for the concrete stored data.** -/
theorem stdStored_ok (I : SchedInp P H) (c_r D₁ D₂ : ℝ) : StoredDataOK (stdStored I c_r D₁ D₂) :=
  storedDataOK_of_resets _ _ (fun _ => resetLocOK (by have := H.hL_ge8; omega) H.κ D₁ c_r _)
    fun _ => resetLocOK (by have := H.hL_ge8; omega) H.κ D₂ c_r _

/-! ## Number of cuts of a stored reset -/

/-- Number of levels, as a power of the clock. -/
lemma resetK_le {c_r t : ℝ} (hc : 0 < c_r) (ht : 0 < t) (ht1 : t ≤ 1) :
    (resetK c_r t : ℝ) ≤ (12 / c_r + 1) * t ^ (-6001 : ℝ) := by
  have h1 : 6 / (t * (c_r / 2)) / t ^ (6000 : ℕ) = 12 / c_r * t ^ (-6001 : ℝ) := by
    rw [Real.rpow_neg ht.le, show (6001 : ℝ) = ((6001 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_succ]
    field_simp
    norm_num
  have h2 : 1 ≤ t ^ (-6001 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by norm_num)
  have h3 : (resetK c_r t : ℝ) ≤ 6 / (t * (c_r / 2)) / t ^ (6000 : ℕ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  rw [h1] at h3
  linarith

lemma l1B_card_le {L : ℕ} [NeZero L] (x : Torus3D L) (R : ℕ) : (l1B x R).card ≤ (2 * R + 1) ^ 3 :=
  ResetGeom.card_torus_l1_ball_le x R

/-- Product of the numbers of sites of the range and of one box. -/
def resetSites (D t : ℝ) : ℕ :=
  (2 * ((resetDepth D t + 1) * resetRad t) + 1) ^ 3 * (2 * resetRad t + 1) ^ 3

/-- Uniform number of cuts of a stored reset. -/
def resetCutBd (D c_r t : ℝ) : ℕ := 4 * 8 * (resetSites D t) ^ 3 * (2 * resetK c_r t + 1)

/-- **Number of cuts of a stored reset.** -/
theorem resetCuts_card {L : ℕ} [NeZero L] (kf : Factor) (D c_r : ℝ) {st : GlobalStageState L} (ht : 0 < st.t)
    (y : Torus3D L) : (resetCuts kf D c_r st y).card ≤ resetCutBd D c_r st.t := by
  set n₁ := (2 * ((resetDepth D st.t + 1) * resetRad st.t) + 1) ^ 3 with hn₁
  set n₂ := (2 * resetRad st.t + 1) ^ 3 with hn₂
  set K := resetK c_r st.t
  have h1 : (l1B y (resetDepth D st.t * resetRad st.t)).card ≤ n₁ := by
    refine (l1B_card_le y _).trans (Nat.pow_le_pow_left ?_ 3)
    have : resetDepth D st.t * resetRad st.t ≤ (resetDepth D st.t + 1) * resetRad st.t :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    omega
  have h2 : ∀ x ∈ l1B y (resetDepth D st.t * resetRad st.t), (oneCuts kf c_r st x).card ≤
      4 * 8 * n₂ ^ 3 * (2 * K + 1) := fun x _ => by
    refine (boxCuts_card_le _ _ _ _ _ (pow_pos ht _)).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      ((Finset.card_le_card (trimBox_sub _ _)).trans (l1B_card_le x _)) 3))
  refine (Finset.card_biUnion_le_card_mul _ _ _ h2).trans ((Nat.mul_le_mul_right _ h1).trans ?_)
  have h3 : n₁ ≤ n₁ ^ 3 := Nat.le_self_pow (by norm_num) _
  calc n₁ * (4 * 8 * n₂ ^ 3 * (2 * K + 1)) ≤ n₁ ^ 3 * (4 * 8 * n₂ ^ 3 * (2 * K + 1)) := Nat.mul_le_mul_right _ h3
    _ = resetCutBd D c_r st.t := by unfold resetCutBd resetSites; rw [← hn₁, ← hn₂]; ring

/-- The number of sites is `O(t^-30)` below the clock of `resetNb_reach`. -/
lemma resetSites_le {D t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hr : (((resetDepth D t + 1) * resetRad t : ℕ) : ℝ) ≤ (t⁻¹) ^ 5) :
    (resetSites D t : ℝ) ≤ 729 * t ^ (-30 : ℝ) := by
  have hi : 1 ≤ t⁻¹ := (one_le_inv₀ ht).2 ht1
  have h5 : 1 ≤ (t⁻¹) ^ 5 := one_le_pow₀ hi
  have hr2 : (resetRad t : ℝ) ≤ (t⁻¹) ^ 5 := by
    refine le_trans ?_ hr
    exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have e1 : ((2 * ((resetDepth D t + 1) * resetRad t) + 1 : ℕ) : ℝ) ≤ 3 * (t⁻¹) ^ 5 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]; linarith
  have e2 : ((2 * resetRad t + 1 : ℕ) : ℝ) ≤ 3 * (t⁻¹) ^ 5 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]; linarith
  have e3 : t ^ (-30 : ℝ) = (t⁻¹) ^ 30 := by
    rw [Real.rpow_neg ht.le, show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
  unfold resetSites
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, e3]
  calc _ ≤ (3 * (t⁻¹) ^ 5) ^ 3 * (3 * (t⁻¹) ^ 5) ^ 3 :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) e1 3) (pow_le_pow_left₀ (Nat.cast_nonneg _) e2 3)
          (by positivity) (by positivity)
    _ = _ := by ring

/-- Constant of the logarithm of the number of cuts of a reset. -/
def resetCutC (c_r : ℝ) : ℝ := Real.log ((12 * 8 + 1) * 729 ^ 3 * (12 / c_r + 1)) + (3 * 30 + 6001)

/-- **`log (M + 1) ≤ C (1 + z)` for a stored reset.** -/
theorem resetCuts_log (H : HorizonConfig P) {D c_r : ℝ} (hc : 0 < c_r) (j : ℕ)
    (hr : (((resetDepth D (H.clock j) + 1) * resetRad (H.clock j) : ℕ) : ℝ) ≤ ((H.clock j)⁻¹) ^ 5) :
    Real.log ((resetCutBd D c_r (H.clock j) + 1 : ℕ) : ℝ) ≤ resetCutC c_r * (1 + H.zClock j) := by
  have h := log_cuts_le H (le_refl j) (m := 8) (by norm_num : (1 : ℝ) ≤ 729)
    (by have := div_pos (by norm_num : (0 : ℝ) < 12) hc; linarith : 1 ≤ 12 / c_r + 1)
    (by norm_num) (by norm_num) (resetSites_le (H.clock_pos j) (H.clock_le_one j) hr)
    (resetK_le hc (H.clock_pos j) (H.clock_le_one j))
  unfold resetCutBd resetCutC
  exact_mod_cast h

/-! ## All bounds together -/

/-- **Numbers of cuts of the concrete stored data**: the clauses `tile`, `r1`, `r2` of `CutBd`.  The
constant and the clock threshold are chosen before the parameters and the horizon. -/
theorem stdStored_bounds (B : ℕ) {c_r D₁ D₂ : ℝ} (hc : 0 < c_r) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) :
    ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ (P : ScaleParams) (H : HorizonConfig P) (I : SchedInp P H), I.B = B →
      H.clock 0 ≤ t₀ → ∃ Mt M1 M2 : Fin H.m → ℕ,
        (∀ s k r K, ((stdStored I c_r D₁ D₂).tsub s k r K).card ≤ Mt s) ∧
        (∀ s x r K, (((stdStored I c_r D₁ D₂).reset1 s).sub x r K).card ≤ M1 s) ∧
        (∀ s x r K, (((stdStored I c_r D₁ D₂).reset2 s).sub x r K).card ≤ M2 s) ∧
        ∀ s, Real.log ((Mt s + 1 : ℕ) : ℝ) ≤ C * (1 + H.zClock (s.val + 1)) ∧
          Real.log ((M1 s + 1 : ℕ) : ℝ) ≤ C * (1 + H.zClock (s.val + 1)) ∧
          Real.log ((M2 s + 1 : ℕ) : ℝ) ≤ C * (1 + H.zClock (s.val + 1)) := by
  obtain ⟨t₁, ht₁, -, h1⟩ := resetNb_reach D₁ hD₁
  obtain ⟨t₂, ht₂, -, h2⟩ := resetNb_reach D₂ hD₂
  have hk : 1 ≤ 12 / c_r + 1 := by have := div_pos (by norm_num : (0 : ℝ) < 12) hc; linarith
  refine ⟨max (max (tileCutC B (12 / c_r + 1) 6001) (resetCutC c_r)) 1, min t₁ t₂,
    lt_max_of_lt_right one_pos, lt_min ht₁ ht₂, fun P H I hB ht => ?_⟩
  subst hB
  refine ⟨tileCutBd I fun s => resetK c_r (H.clock s.val),
    fun s => resetCutBd D₁ c_r (H.clock (s.val + 1)), fun s => resetCutBd D₂ c_r (H.clock (s.val + 1)),
    schedTsub_card_le _ fun s => pow_pos (H.clock_pos _) _,
    fun s x r _ => resetCuts_card H.κ D₁ c_r (st := recEnv (H.clock (s.val + 1)) 0 r) (H.clock_pos _) x,
    fun s x r _ => resetCuts_card H.κ D₂ c_r (st := recEnv (H.clock (s.val + 1)) 0 r) (H.clock_pos _) x,
    fun s => ?_⟩
  have hz : 0 ≤ 1 + H.zClock (s.val + 1) := by have := zClock_nonneg P H (s.val + 1); linarith
  have hcl := (sched_clock_anti H (Nat.zero_le (s.val + 1))).trans ht
  refine ⟨?_, ?_, ?_⟩
  · exact (schedTsub_log I (fun s => resetK c_r (H.clock s.val)) hk (by norm_num)
      (fun s => resetK_le hc (H.clock_pos _) (H.clock_le_one _)) s).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hz)
  · exact (resetCuts_log H hc _ (h1 _ (H.clock_pos _) (hcl.trans (min_le_left _ _)))).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hz)
  · exact (resetCuts_log H hc _ (h2 _ (H.clock_pos _) (hcl.trans (min_le_right _ _)))).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hz)

end

end Anderson3D.GapA.Sched
