import Anderson3D.GapAExec2Dag
import Anderson3D.GapCGlueAssem

/-!
# Part A: `SweepDagData` for the stored run of the concrete schedule

* `dagGeom_sched`: the ranges `DagGeom` for `schedRunLoc`, if the two resets read within
  `t_{s+1}^-10 / 2`.
* `runTileCuts_sub_dag`: the cuts of the tile of `y` are among the cuts of the predecessors of the node
  `prelimReset s y`.
* `dagBoundOf_ord`, `dagBoundOf_heat`: the logarithmic bounds from those of the numbers of added cuts.
* `schedDagData`: **the sweep data with the empty failure event**; `GapCGlue.schedOrdData` puts in
  `ordFail`, and its input `hcut` is `runTileCuts_sub_dag`.
-/

namespace Anderson3D.GapA.Exec

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset
open Anderson3D.Multiscale Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.GapA.Sched
open Anderson3D.GapBIn
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-! ## 1. Numbers -/

/-- Clock threshold of the ranges. -/
def dagT (B : ℕ) : ℝ := min (schedTstar B) (1 / (2 * swR B + 1))

lemma dagT_pos (B : ℕ) : 0 < dagT B :=
  lt_min (schedTstar_pos B) (one_div_pos.mpr (by linarith [swR_nn B]))

/-- The number of sites within the diameter of a box. -/
def boxCount (H : HorizonConfig P) (B : ℕ) (s : Fin H.m) : ℕ :=
  (2 * ⌊swR B * H.clock s.val ^ (-6 : ℝ)⌋₊ + 1) ^ 3

/-- Constant of `log (boxCount + 1)`. -/
def boxCountC (B : ℕ) : ℝ := 3 * Real.log (2 * swR B + 2) + 18

lemma boxCountC_nn (B : ℕ) : 0 ≤ boxCountC B := by
  have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * swR B + 2 by linarith [swR_nn B])
  unfold boxCountC; linarith

lemma log_boxCount (H : HorizonConfig P) (B : ℕ) (s : Fin H.m) :
    Real.log ((boxCount H B s : ℝ) + 1) ≤ boxCountC B * (1 + H.zClock s.val) := by
  have h0 := H.clock_pos s.val
  have hw := swR_nn B
  have hz := zClock_nonneg P H s.val
  have h1 : (1 : ℝ) ≤ H.clock s.val ^ (-6 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 (H.clock_le_one _) (by norm_num)
  set A := H.clock s.val ^ (-6 : ℝ) with hA
  have h2 : (⌊swR B * A⌋₊ : ℝ) ≤ swR B * A := Nat.floor_le (by positivity)
  have h3 : (0 : ℝ) ≤ (⌊swR B * A⌋₊ : ℝ) := Nat.cast_nonneg _
  have h4 : (boxCount H B s : ℝ) + 1 ≤ ((2 * swR B + 2) * A) ^ 3 := by
    have e : (boxCount H B s : ℝ) = (2 * (⌊swR B * A⌋₊ : ℝ) + 1) ^ 3 := by
      unfold boxCount; push_cast; rfl
    have h5 : (2 * (⌊swR B * A⌋₊ : ℝ) + 1) + 1 ≤ (2 * swR B + 2) * A := by nlinarith
    rw [e]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h5 3)
    nlinarith [pow_nonneg h3 2, pow_nonneg h3 3]
  have h6 : 0 < 2 * swR B + 2 := by linarith
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ 2 * swR B + 2 by linarith)
  have hlA : Real.log A = 6 * H.zClock s.val := by
    rw [hA, ← exp_mul_zClock P H s.val 6, Real.log_exp]
  calc Real.log ((boxCount H B s : ℝ) + 1) ≤ Real.log (((2 * swR B + 2) * A) ^ 3) :=
        Real.log_le_log (by positivity) h4
    _ = 3 * (Real.log (2 * swR B + 2) + 6 * H.zClock s.val) := by
        rw [Real.log_pow, Real.log_mul h6.ne' (by positivity), hlA]; norm_num
    _ ≤ boxCountC B * (1 + H.zClock s.val) := by unfold boxCountC; nlinarith

/-- Half of the step radius is enough for the box. -/
lemma box_range (H : HorizonConfig P) (B : ℕ) (ht : H.clock 0 ≤ dagT B) (s : Fin H.m) :
    swR B * H.clock s.val ^ (-6 : ℝ) ≤ H.clock (s.val + 1) ^ (-10 : ℝ) / 2 := by
  have hw := swR_nn B
  have h0 := H.clock_pos (s.val + 1)
  have h1 : H.clock s.val ^ (-6 : ℝ) ≤ H.clock (s.val + 1) ^ (-9 : ℝ) :=
    (Real.rpow_le_rpow_of_nonpos h0 (sched_clock_anti H (Nat.le_succ _)) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_ge h0 (H.clock_le_one _) (by norm_num))
  have h2 : H.clock (s.val + 1) ^ (-9 : ℝ) = H.clock (s.val + 1) * H.clock (s.val + 1) ^ (-10 : ℝ) := by
    rw [← Real.rpow_one_add' h0.le (by norm_num)]; norm_num
  have h3 : (2 * swR B + 1) * H.clock (s.val + 1) ≤ 1 := by
    have h4 := (sched_clock_anti H (Nat.zero_le (s.val + 1))).trans (ht.trans (min_le_right _ _))
    rw [le_div_iff₀ (by linarith)] at h4
    linarith
  have h5 := Real.rpow_nonneg h0.le (-10 : ℝ)
  have h6 := mul_le_mul_of_nonneg_left h1 hw
  rw [h2] at h6
  have h7 : swR B * H.clock (s.val + 1) ≤ 1 / 2 := by linarith
  have h8 := mul_le_mul_of_nonneg_right h7 h5
  linarith

/-! ## 2. Bounds of the recurrence -/

section Bounds

variable {N0 : ℕ} {N Mt M1 Mc : Fin H.m → ℕ} {M2 : ℕ → ℕ} {C Cn : ℝ}

lemma dagBoundOf_pos (v : ReplayNode H.L P.Nc H.m) : 1 ≤ dagBoundOf N0 N Mt M1 Mc M2 v := by
  cases v with
  | tileColor s l x => exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  | secondReset s x => exact le_rfl
  | _ => exact Nat.succ_pos _

theorem dagBoundOf_ord (hC : 0 ≤ C) (hCn : 0 ≤ Cn) (h0 : Real.log ((N0 : ℝ) + 1) ≤ C * (1 + H.zClock 0))
    (hN : ∀ s : Fin H.m, Real.log ((N s : ℝ) + 1) ≤ Cn * (1 + H.zClock s.val))
    (ht : ∀ s : Fin H.m, Real.log ((Mt s : ℝ) + 1) ≤ C * (1 + H.zClock (s.val + 1)))
    (h1 : ∀ s : Fin H.m, Real.log ((M1 s : ℝ) + 1) ≤ C * (1 + H.zClock (s.val + 1)))
    (h2 : ∀ n ≤ H.m, Real.log ((M2 n : ℝ) + 1) ≤ C * (1 + H.zClock n))
    (v : ReplayNode H.L P.Nc H.m) (hv : v.isClearingLayer = false) :
    Real.log (dagBoundOf N0 N Mt M1 Mc M2 v : ℝ) ≤ (2 * C + Cn) * (1 + H.zClock v.stageIdx) := by
  have hz := zClock_nonneg P H v.stageIdx
  have hmono : ∀ {a : ℝ}, a ≤ 2 * C + Cn → a * (1 + H.zClock v.stageIdx) ≤
      (2 * C + Cn) * (1 + H.zClock v.stageIdx) := fun h => mul_le_mul_of_nonneg_right h (by linarith)
  cases v with
  | init x =>
    change Real.log ((N0 + 1 : ℕ) : ℝ) ≤ _
    push_cast
    exact h0.trans (hmono (by linarith))
  | tileColor s l x =>
    change Real.log (((Mt s + 1) * (N s * (M2 s.val + 1) + 1) : ℕ) : ℝ) ≤ _
    have hzz : H.zClock s.val ≤ H.zClock (s.val + 1) := zClock_mono P H (Nat.le_succ _)
    have hn : (0 : ℝ) ≤ N s := Nat.cast_nonneg _
    have hm : (0 : ℝ) ≤ M2 s.val := Nat.cast_nonneg _
    have ha : (0 : ℝ) < (Mt s : ℝ) + 1 := by positivity
    have e1 : (N s : ℝ) * ((M2 s.val : ℝ) + 1) + 1 ≤ ((N s : ℝ) + 1) * ((M2 s.val : ℝ) + 1) := by
      nlinarith
    have e2 := Real.log_le_log (by positivity) e1
    rw [Real.log_mul (by positivity) (by positivity)] at e2
    push_cast
    rw [Real.log_mul ha.ne' (by positivity)]
    have e3 := h2 s.val s.isLt.le
    have e4 := mul_le_mul_of_nonneg_left hzz hC
    have e5 := mul_le_mul_of_nonneg_left hzz hCn
    have e6 := ht s
    have e7 := hN s
    change _ ≤ (2 * C + Cn) * (1 + H.zClock (s.val + 1))
    linarith
  | prelimReset s x =>
    change Real.log ((M1 s + 1 : ℕ) : ℝ) ≤ _
    push_cast
    exact (h1 s).trans (hmono (by linarith))
  | clearingAnchor s x => exact absurd hv (by simp [ReplayNode.isClearingLayer])
  | secondReset s x =>
    change Real.log ((1 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_one, Real.log_one]
    exact mul_nonneg (by linarith) (by linarith)

theorem dagBoundOf_heat
    (hc : ∀ s : Fin H.m, Real.log ((Mc s : ℝ) + 1) ≤ C * (1 + H.zClock (s.val + 1)) ^ 2)
    (v : ReplayNode H.L P.Nc H.m) (hv : v.isClearingLayer = true) :
    Real.log (dagBoundOf N0 N Mt M1 Mc M2 v : ℝ) ≤ C * (1 + H.zClock v.stageIdx) ^ 2 := by
  cases v with
  | clearingAnchor s x =>
    change Real.log ((Mc s + 1 : ℕ) : ℝ) ≤ _
    push_cast
    exact hc s
  | _ => exact absurd hv (by simp [ReplayNode.isClearingLayer])

end Bounds

/-! ## 3. The concrete schedule -/

section Sched

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {privSite : PrivCoord → Torus3D H.L}
  {I : SchedInp P H} (F : SeedFam P_priv I privSite) (A_pass : ℝ) (B0 : ℕ) (Cc : ℝ)
  {T : StoredData I}

/-- **The ranges of the layers of the stored run.** -/
theorem dagGeom_sched (hT : StoredDataOK T) (S0 : Stage0StartData P H) (ht : H.clock 0 ≤ dagT I.B)
    (h1 : ∀ s x, ∀ y ∈ (T.reset1 s).Nb x,
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ) / 2)
    (h2 : ∀ s x, ∀ y ∈ (T.reset2 s).Nb x,
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ) / 2) :
    DagGeom (schedRunLoc F A_pass B0 Cc T S0) (fun s => swR I.B * H.clock s.val ^ (-6 : ℝ))
      (boxCount H I.B) := by
  have hsw := fun s : Fin H.m => swGeom_schedLoc F A_pass s
    ((sched_clock_anti H (Nat.zero_le _)).trans (ht.trans (min_le_left _ _))) (hT.tsub s)
  have h10 : ∀ n, 0 ≤ H.clock n ^ (-10 : ℝ) := fun n => Real.rpow_nonneg (H.clock_pos n).le _
  exact
    { anc := fun s => (hsw s).anc
      order := fun s => (hsw s).order
      sep := fun s => (hsw s).sep
      box := fun s => (hsw s).diam
      nn := fun s => mul_nonneg (swR_nn _) (Real.rpow_nonneg (H.clock_pos _).le _)
      le := fun s => (box_range H I.B ht s).trans (by linarith [h10 (s.val + 1)])
      count := fun s x => by
        refine le_trans (Finset.card_le_card fun y hy => ?_)
          (ResetGeom.card_torus_l1_ball_le x ⌊swR I.B * H.clock s.val ^ (-6 : ℝ)⌋₊)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_floor (Finset.mem_filter.mp hy).2⟩
      r1 := fun s x y hy => (h1 s x y hy).trans (by linarith [h10 (s.val + 1)])
      cl := fun _ _ _ hy => (Finset.mem_filter.mp hy).2
      cl' := fun s x y hy => by
        have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).2).2
        rwa [ResetGeom.torusL1Dist_comm] at h
      r2 := fun s s' hs x y hy => by
        have h3 := h2 s' x y hy
        rw [hs] at h3
        have h4 : H.clock s.val ^ (-10 : ℝ) ≤ H.clock (s.val + 1) ^ (-10 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (H.clock_pos _) (sched_clock_anti H (Nat.le_succ _)) (by norm_num)
        linarith [box_range H I.B ht s] }

/-- **The cuts of the tile of `y` are among the cuts of the predecessors of `prelimReset s y`.** -/
theorem runTileCuts_sub_dag (hT : StoredDataOK T) (S0 : Stage0StartData P H)
    (ht : H.clock 0 ≤ dagT I.B) (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (y : Torus3D H.L) :
    runTileCuts (schedRunLoc F A_pass B0 Cc T S0) ω s ((I.grid s).tileOf y) ⊆
      ((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds (.prelimReset s y)).biUnion
        (dagCutsOf (schedRunLoc F A_pass B0 Cc T S0) ω) := by
  set D := schedRunLoc F A_pass B0 Cc T S0 with hD
  have hOK : RunLocOK D P.u P.v := schedRunLocOK F A_pass B0 Cc hT S0
  set k := (I.grid s).tileOf y with hk
  have h1 := tileCuts_sub_sweep (ω := ω) hOK s (runPair D P.u P.v ω s.val) k
  refine h1.trans (sweep_sub_dag s y _ ?_)
  have hsw := swGeom_schedLoc F A_pass s
    ((sched_clock_anti H (Nat.zero_le _)).trans (ht.trans (min_le_left _ _))) (hT.tsub s)
  have h2 := hsw.diam k y (subset_enl _ _ ((I.grid s).mem_tile.2 hk.symm)) (chargeSite I s k)
    (subset_enl _ _ (chargeSite_mem I s k))
  exact h2.trans ((box_range H I.B ht s).trans
    (by linarith [Real.rpow_nonneg (H.clock_pos (s.val + 1)).le (-10 : ℝ)]))

/-- **`SweepDagData` of the stored run, with the empty failure event.**  Inputs: the ranges of the two
resets, the numbers of added cuts and their logarithms, and the number of initial cuts. -/
def schedDagData {K : SweepConsts} (hT : StoredDataOK T) (S0 : Stage0StartData P H)
    (ht : H.clock 0 ≤ dagT I.B)
    (h1 : ∀ s x, ∀ y ∈ (T.reset1 s).Nb x,
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ) / 2)
    (h2 : ∀ s x, ∀ y ∈ (T.reset2 s).Nb x,
      (ResetGeom.torusL1Dist H.L x y : ℝ) ≤ (H.clock (s.val + 1)) ^ (-10 : ℝ) / 2)
    {Mt M1 Mc : Fin H.m → ℕ} {M2 : ℕ → ℕ}
    (hM : CutBd (schedRunLoc F A_pass B0 Cc T S0) Mt M1 Mc M2) {C : ℝ} (hC : 0 ≤ C)
    (hl0 : Real.log ((S0.initCuts.card : ℝ) + 1) ≤ C * (1 + H.zClock 0))
    (hlt : ∀ s : Fin H.m, Real.log ((Mt s : ℝ) + 1) ≤ C * (1 + H.zClock (s.val + 1)))
    (hl1 : ∀ s : Fin H.m, Real.log ((M1 s : ℝ) + 1) ≤ C * (1 + H.zClock (s.val + 1)))
    (hl2 : ∀ n ≤ H.m, Real.log ((M2 n : ℝ) + 1) ≤ C * (1 + H.zClock n))
    (hlc : ∀ s : Fin H.m, Real.log ((Mc s : ℝ) + 1) ≤ C * (1 + H.zClock (s.val + 1)) ^ 2)
    (hKo : 2 * C + boxCountC I.B ≤ K.C_ord_cut) (hKh : C ≤ K.C_heat_cut) :
    SweepDagData P H P_priv privSite K where
  dagCuts := dagCutsOf (schedRunLoc F A_pass B0 Cc T S0)
  dagBound := dagBoundOf S0.initCuts.card (boxCount H I.B) Mt M1 Mc M2
  hdagBound_pos := dagBoundOf_pos
  hdagBound_ord := fun v hv =>
    (dagBoundOf_ord hC (boxCountC_nn I.B) hl0 (log_boxCount H I.B) hlt hl1 hl2 v hv).trans
      (mul_le_mul_of_nonneg_right hKo (by linarith [zClock_nonneg P H v.stageIdx]))
  hdagBound_heat := fun v hv => (dagBoundOf_heat hlc v hv).trans
    (mul_le_mul_of_nonneg_right hKh (by positivity))
  hdag_step := fun _ v => dagCuts_step (schedRunLocOK F A_pass B0 Cc hT S0)
    (dagGeom_sched F A_pass B0 Cc hT S0 ht h1 h2) hM v
  ordNumFail := fun _ _ => ∅
  ordNumFail_supp := fun _ _ => emptyFail_supp _
  ordNumFail_cyl := fun _ _ => emptyFail_cyl _ (Real.exp_pos _).le

/-- The number of initial cuts, from its polynomial bound. -/
lemma log_initCuts {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (h : (n : ℝ) ≤ H.clock 0 ^ (-a)) :
    Real.log ((n : ℝ) + 1) ≤ (1 + a) * (1 + H.zClock 0) := by
  have h1 : (1 : ℝ) ≤ H.clock 0 ^ (-a) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (H.clock_pos 0) (H.clock_le_one 0) (by linarith)
  have hz := zClock_nonneg P H 0
  have hl : Real.log (H.clock 0 ^ (-a)) = a * H.zClock 0 := by
    rw [← exp_mul_zClock P H 0 a, Real.log_exp]
  have h2 : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * H.clock 0 ^ (-a)) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), hl] at h2
  have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  nlinarith

end Sched

end

end Anderson3D.GapA.Exec
