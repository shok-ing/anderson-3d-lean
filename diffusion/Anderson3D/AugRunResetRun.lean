import Anderson3D.AugRunReset
import Anderson3D.AugSweepIface

/-!
# (R9) for the finished run

* `HalfView.close`: rows and factors through the commit and the second reset of one stage.
* `StageView.first_reset`: the same through the first reset.
* `finR9 : FinR9 k` for every `k`. The constant `resetK k` is a function of the constants `k` only: no disorder,
  horizon or volume. The step `q = k.q` enters through the band constants `refP k` and through `clock n ≤ 2 clock (n+1)`.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.StageTrans
open Anderson3D.GapBIn (cOut)
open Anderson3D.SweepReset Anderson3D.GapCLegal Anderson3D.OrdinaryTile Anderson3D.GapCRow
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc
open AndersonTools

noncomputable section

lemma sum_sq_add_le {ι : Type*} (S : Finset ι) {T : ℝ} (hT : 0 ≤ T) (f g : ι → ℂ) :
    T * ∑ j ∈ S, ‖f j + g j‖ ^ 2 ≤ 2 * (T * ∑ j ∈ S, ‖f j‖ ^ 2) + 2 * (T * ∑ j ∈ S, ‖g j‖ ^ 2) := by
  have h : ∑ j ∈ S, ‖f j + g j‖ ^ 2 ≤ ∑ j ∈ S, (2 * ‖f j‖ ^ 2 + 2 * ‖g j‖ ^ 2) :=
    Finset.sum_le_sum fun j _ => by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f j) (g j)) 2
      nlinarith [sq_nonneg (‖f j‖ - ‖g j‖)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  have := mul_le_mul_of_nonneg_left h hT
  linarith

lemma sum_sq_mono {ι : Type*} {S S' : Finset ι} (h : S' ⊆ S) {T : ℝ} (hT : 0 ≤ T) (f : ι → ℂ) :
    T * ∑ j ∈ S', ‖f j‖ ^ 2 ≤ T * ∑ j ∈ S, ‖f j‖ ^ 2 :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _) hT

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}
  {z : Hz k} {T : StoredData z.I}

/-- Constant of the rows of a commit. -/
def comK (k : Consts3 ha hab hb) : ℝ := 2 * locC (cOut (refP k) k.C₅) + 2

lemma comK_nonneg (k : Consts3 ha hab hb) : 0 ≤ comK k := by
  have h := locC_nonneg (show 0 ≤ cOut (refP k) k.C₅ from le_max_of_le_right (by positivity))
  unfold comK; positivity

lemma logK_nonneg (k : Consts3 ha hab hb) : 0 ≤ logK k := mul_nonneg k.hCθ.le (logConst_pos exp3_pos).le

lemma sitC_nonneg (k : Consts3 ha hab hb) : 0 ≤ sitC (refP k) := by
  have hCr := (refP k).hcr_pos.le.trans (refP k).hcr_le
  have hMa : 0 ≤ (refP k).M_aux := (refP k).hMaux_pos.le
  unfold sitC; positivity

/-- **Rows and factors through commit and second reset.** -/
theorem HalfView.close {ω : z.Om} {n : ℕ} {mid N : GlobalStageState z.H.L} (V : HalfView z ω n mid N)
    (ht : mid.t = z.H.clock (n + 1)) (hleg : LegalStageBoundary z.P z.H (fullOmegaTrueSign ω) N) :
    N.t = mid.t ∧ N.activeSet ⊆ mid.activeSet ∧ ∀ i ∈ N.activeSet,
      mid.t * ∑ j ∈ N.activeSet, ‖N.fullRes i j - mid.fullRes i j‖ ^ 2 ≤
        2 * (resetRowC z.P * budget3 z.H exp3 k.Cθ n) ^ 2 +
          2 * (comK k * z.H.clock (n + 1) ^ Freedman.sPar) ∧
      ‖N.siteA i - mid.siteA i‖ ≤ sitC z.P * budget3 z.H exp3 k.Cθ n := by
  have hB := budget3_nonneg z n
  have hs : 0 ≤ sitC z.P := sitC_nonneg k
  have hp : 0 ≤ comK k * z.H.clock (n + 1) ^ Freedman.sPar :=
    mul_nonneg (comK_nonneg k) (Real.rpow_nonneg (z.H.clock_pos _).le _)
  have hε : budget3 z.H exp3 k.Cθ n ≤ z.P.c_r / 2 := by
    linarith [budget_small z n, precBd_nonneg z.H n]
  cases V with
  | noclear =>
    refine ⟨rfl, subset_rfl, fun i hi => ⟨?_, ?_⟩⟩
    · simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, mul_zero]
      positivity
    · rw [sub_self, norm_zero]; positivity
  | clear V F hcl R hTT zz rs hz =>
    have hsub : (applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F).activeSet ⊆ mid.activeSet :=
      CommitRows.surv_sub (P := z.P) (H := z.H) (η := fullOmegaTrueSign ω) (st := mid) (V := V) (F := F)
    refine ⟨rfl, hsub, fun i hi => ?_⟩
    have hi' : i ∈ (applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F).activeSet := hi
    have r1 := reset_row_legal _ hTT zz rs hleg (hz.trans hε) hz hi'
    have r2 := R.h1_row_sq hi'
    have r3 := reset_A_legal _ zz rs hleg (hz.trans hε) hz hi'
    rw [applySimultaneousCommit_siteA_surv mid z.P.σ (fullOmegaTrueSign ω) V F hi'] at r3
    refine ⟨?_, r3⟩
    rw [ht] at r2
    have ht0 : 0 ≤ mid.t := ht ▸ (z.H.clock_pos _).le
    have e := sum_sq_add_le (applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F).activeSet ht0
      (fun j => (updateActiveR (applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F)
        (fun i => ((applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F).site i.1).rExact + zz i) rs).fullRes i j -
        (applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F).fullRes i j)
      (fun j => (applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F).fullRes i j - mid.fullRes i j)
    simp only [sub_add_sub_cancel] at e
    refine e.trans (add_le_add (mul_le_mul_of_nonneg_left r1 zero_le_two)
      (mul_le_mul_of_nonneg_left ?_ zero_le_two))
    rw [ht]
    exact r2

/-- The first reset of an abstract stored run. -/
lemma next_row {P : ScaleParams} {H : HorizonConfig P} {X : Type} {V : X → Type} {D : ExecDataM P H X V}
    {ω : FullOmega H.L H.m X V} {s : Fin H.m} {st : ℝ → GlobalStageState H.L} {E e₀ : ℝ} {i : Torus3D H.L}
    (hTT : IsUnit (termBlockReal (execSweepStateM D ω s st E)).det)
    (hleg : LegalStageBoundary P H (fullOmegaTrueSign ω) (execNextM D ω s st E))
    (hz : ‖execZM D ω s st E‖ ≤ e₀) (hε : e₀ ≤ P.c_r / 2)
    (hi : i ∈ (execSweepStateM D ω s st E).activeSet) :
    (execNextM D ω s st E).t * ∑ j ∈ (execSweepStateM D ω s st E).activeSet,
        ‖(execNextM D ω s st E).fullRes i j - (execSweepStateM D ω s st E).fullRes i j‖ ^ 2 ≤
        (resetRowC P * e₀) ^ 2 ∧
      ‖(execNextM D ω s st E).siteA i - (execSweepStateM D ω s st E).siteA i‖ ≤ sitC P * e₀ :=
  ⟨reset_row_legal (H := H) (execSweepStateM D ω s st E) hTT (execZM D ω s st E) _ hleg (hz.trans hε) hz hi,
    reset_A_legal (H := H) (execSweepStateM D ω s st E) (execZM D ω s st E) _ hleg (hz.trans hε) hz hi⟩

/-- **Rows and factors through the first reset.** -/
theorem StageView.first_reset {ω : z.Om} {n : ℕ} {hn : n + 1 ≤ z.H.m} {st : ℝ → GlobalStageState z.H.L}
    {cuts : Finset ℝ} {E : ℝ} {N : GlobalStageState z.H.L} (V : StageView z T ω n hn st cuts E N)
    (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T) (h4 : JoinRow z T)
    (hE : E ∈ Ioo z.P.u z.P.v) {i : Torus3D z.H.L}
    (hi : i ∈ (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E).activeSet) :
    z.H.clock (n + 1) * ∑ j ∈ (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E).activeSet,
        ‖(execNextM (Ex3 z T) ω ⟨n, hn⟩ st E).fullRes i j -
          (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E).fullRes i j‖ ^ 2 ≤
        (resetRowC z.P * (budget3 z.H exp3 k.Cθ n + precBd z.H n)) ^ 2 ∧
      ‖(execNextM (Ex3 z T) ω ⟨n, hn⟩ st E).siteA i - (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E).siteA i‖ ≤
        sitC z.P * (budget3 z.H exp3 k.Cθ n + precBd z.H n) := by
  obtain ⟨hleg, ht⟩ := V.mid_legal L h1 h2 h3 h4 hE
  have hin := V.buf
  have hnp := mem_execCuts_of_prev V.off
  have hD : RunLocOK (RL3 z T) z.P.u z.P.v := schedRunLocOK _ _ _ _ L.ok z.S0
  have hTT := termBlock_storedExec (rad := (stdRad z.H k.Kr ·.val)) hD hin.2.rest.1 hE
    (hin.1.2.energy E hE hnp) V.off
  have hz0 : 0 ≤ budget3 z.H exp3 k.Cθ n + precBd z.H n :=
    add_nonneg (budget3_nonneg z n) (precBd_nonneg z.H n)
  have hz : ‖execZM (Ex3 z T) ω ⟨n, hn⟩ st E‖ ≤ budget3 z.H exp3 k.Cθ n + precBd z.H n :=
    (pi_norm_le_iff_of_nonneg hz0).2 fun x => root_small (s := ⟨n, hn⟩) L h1 h2 h3 h4 hin hE V.off x
  have h := next_row (P := z.P) (H := z.H) (i := i) hTT hleg hz (budget_small z n) hi
  rw [ht] at h
  exact h

/-- **The constant of (R9).** -/
def resetK (k : Consts3 ha hab hb) : ℝ :=
  1 + 12 * (resetRowC (refP k) * (logK k + 16)) ^ 2 + 8 * comK k + 4 * (diagC (refP k) / (refP k).c_r) +
    sitC (refP k) * (2 * logK k + 17)

lemma sq_ge_self {x : ℝ} (h : 1 ≤ x) : x ≤ x ^ 2 := by nlinarith

/-- **(R9) for the finished run**, for every choice of the constants. -/
theorem finR9 (k : Consts3 ha hab hb) : FinR9 k := by
  refine ⟨max 1 (resetK k), le_max_left _ _, ?_⟩
  intro z T L h1 h2 h3 h4 h5 G ω n hn hn1 hlate E hE hc
  have V := run_stageView L h1 h2 h3 h4 h5 G ω n hn hE hc
  intro st
  change StageView z T ω n hn st _ E _ at V
  set N := (run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).state E with hN
  clear_value N st
  set se := execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E with hse
  set mid := execNextM (Ex3 z T) ω ⟨n, hn⟩ st E with hmid
  obtain ⟨-, hst⟩ := V.in_legal hE
  obtain ⟨hmleg, hmt⟩ := V.mid_legal L h1 h2 h3 h4 hE
  obtain ⟨hNm, hs1', hs2⟩ := V.half.close hmt V.legal
  have hNt : N.t = z.H.clock (n + 1) := hNm.trans hmt
  have hs1 : N.activeSet ⊆ se.activeSet := fun i hi => mem_next_iff.1 (hs1' hi)
  -- numbers
  have t0 := z.H.clock_pos n
  have t1 := z.H.clock_pos (n + 1)
  have l0 := z.H.clock_le_one n
  have hle : z.H.clock (n + 1) ≤ z.H.clock n := clock_succ_le z.H n
  have hq : z.H.clock n ≤ 2 * z.H.clock (n + 1) := by
    have h : 3 / 4 < z.P.q := k.hq_lo
    rw [z.H.clock_succ]; nlinarith
  have hrate : rateExp = exp3 / 2 := by unfold rateExp exp3; ring
  set x := z.H.clock n ^ rateExp with hxd
  have hx0 : 0 ≤ x := Real.rpow_nonneg t0.le _
  have hx1 : x ≤ 1 := Real.rpow_le_one t0.le l0 (by unfold rateExp Freedman.aStarPar Freedman.sPar; norm_num)
  have p1 : z.H.clock (n + 1) ^ Freedman.sPar ≤ x ^ 2 := by
    rw [hxd, ← Real.rpow_natCast, ← Real.rpow_mul t0.le]
    exact (Real.rpow_le_rpow t1.le hle (by unfold Freedman.sPar; norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_ge t0 l0 (by unfold rateExp Freedman.aStarPar Freedman.sPar; norm_num))
  have p2 : Real.sqrt (z.H.clock n) ≤ x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge t0 l0 (by unfold rateExp Freedman.aStarPar Freedman.sPar; norm_num)
  have p3 : ∀ t : ℝ, 0 ≤ t → t ≤ z.H.clock n → t ^ (5000 : ℕ) ≤ x := fun t ht hts => by
    refine (pow_le_pow_left₀ ht hts _).trans ?_
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge t0 l0 ?_
    unfold rateExp Freedman.aStarPar Freedman.sPar; norm_num
  have p4 : budget3 z.H exp3 k.Cθ n ≤ logK k * x := by
    rw [hxd, hrate]; exact logBudget z.H k.hCθ.le exp3_pos n t1 hle
  have p5 : precBd z.H n ≤ 16 * x := by
    unfold precBd
    linarith [p3 _ t0.le le_rfl, p3 _ t1.le hle]
  have c1 : resetRowC z.P = resetRowC (refP k) := rfl
  have c2 : sitC z.P = sitC (refP k) := rfl
  have c3 : diagC z.P / z.P.c_r = diagC (refP k) / (refP k).c_r := rfl
  have b0 := budget3_nonneg z n
  have b1 := precBd_nonneg z.H n
  have k1 := resetRowC_nonneg (refP k)
  have k2 := sitC_nonneg k
  have k3 := comK_nonneg k
  have k4 := logK_nonneg k
  have k5 : 0 ≤ diagC (refP k) / (refP k).c_r := div_nonneg (diagC_pos _).le (refP k).hcr_pos.le
  set Y := resetRowC (refP k) * (logK k + 16) with hY
  have hY0 : 0 ≤ Y := by positivity
  have m1 : (resetRowC z.P * (budget3 z.H exp3 k.Cθ n + precBd z.H n)) ^ 2 ≤ Y ^ 2 * x ^ 2 := by
    rw [c1, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    refine (mul_le_mul_of_nonneg_left (add_le_add p4 p5) k1).trans (le_of_eq ?_)
    rw [hY]; ring
  have m2 : (resetRowC z.P * budget3 z.H exp3 k.Cθ n) ^ 2 ≤ Y ^ 2 * x ^ 2 := by
    refine le_trans ?_ m1
    rw [c1]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) k1) 2
  have m3 : comK k * z.H.clock (n + 1) ^ Freedman.sPar ≤ comK k * x ^ 2 := mul_le_mul_of_nonneg_left p1 k3
  have hR : resetK k = 1 + 12 * Y ^ 2 + 8 * comK k + 4 * (diagC (refP k) / (refP k).c_r) +
    sitC (refP k) * (2 * logK k + 17) := rfl
  have hC1 : 1 ≤ max 1 (resetK k) := le_max_left _ _
  have hC2 : resetK k ≤ max 1 (resetK k) := le_max_right _ _
  set C := max 1 (resetK k) with hCd
  have hCC : C ≤ C ^ 2 := sq_ge_self hC1
  have k6 : 0 ≤ sitC (refP k) * (2 * logK k + 17) := by positivity
  have hY2 : 0 ≤ Y ^ 2 := sq_nonneg Y
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hx3 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
  -- change of the scale
  have scale : ∀ {S B : ℝ}, 0 ≤ S → z.H.clock (n + 1) * S ≤ B → (st E).t * S ≤ 2 * B := fun hS h => by
    rw [hst]
    have := mul_le_mul_of_nonneg_right hq hS
    linarith
  have first : ∀ i ∈ N.activeSet, z.H.clock (n + 1) * ∑ j ∈ N.activeSet, ‖mid.fullRes i j - se.fullRes i j‖ ^ 2 ≤
      Y ^ 2 * x ^ 2 := fun i hi =>
    (sum_sq_mono (S := se.activeSet) hs1 t1.le fun j => mid.fullRes i j - se.fullRes i j).trans
      ((V.first_reset L h1 h2 h3 h4 hE (hs1 hi)).1.trans m1)
  have second : ∀ i ∈ N.activeSet, z.H.clock (n + 1) * ∑ j ∈ N.activeSet, ‖N.fullRes i j - mid.fullRes i j‖ ^ 2 ≤
      2 * (Y ^ 2 * x ^ 2) + 2 * (comK k * x ^ 2) := fun i hi => by
    have h := (hs2 i hi).1
    rw [hmt] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left m2 zero_le_two)
      (mul_le_mul_of_nonneg_left m3 zero_le_two))
  have nn : ∀ (S : Finset (Torus3D z.H.L)) (f : Torus3D z.H.L → ℂ), 0 ≤ ∑ j ∈ S, ‖f j‖ ^ 2 := fun S f =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨hs1, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have e := sum_sq_add_le N.activeSet t1.le (fun j => N.fullRes i j - mid.fullRes i j)
      (fun j => mid.fullRes i j - se.fullRes i j)
    simp only [sub_add_sub_cancel] at e
    have e1 := scale (nn _ fun j => N.fullRes i j - se.fullRes i j)
      (e.trans (add_le_add (mul_le_mul_of_nonneg_left (second i hi) zero_le_two)
        (mul_le_mul_of_nonneg_left (first i hi) zero_le_two)))
    refine e1.trans ?_
    rw [hst, ← hxd, mul_pow C x]
    calc _ = (12 * Y ^ 2 + 8 * comK k) * x ^ 2 := by ring
      _ ≤ C ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hx2
  · have w := pre_ward hmleg (hs1' hi)
    rw [hmt, c3] at w
    have w' := (sum_sq_mono hs1' t1.le fun j => mid.fullRes i j).trans w
    have f1 : ∑ j ∈ N.activeSet, ‖se.fullRes i j - mid.fullRes i j‖ ^ 2 =
        ∑ j ∈ N.activeSet, ‖mid.fullRes i j - se.fullRes i j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [norm_sub_rev]
    have f' : z.H.clock (n + 1) * ∑ j ∈ N.activeSet, ‖se.fullRes i j - mid.fullRes i j‖ ^ 2 ≤ Y ^ 2 * x ^ 2 := by
      rw [f1]; exact first i hi
    have e := sum_sq_add_le N.activeSet t1.le (fun j => se.fullRes i j - mid.fullRes i j)
      (fun j => mid.fullRes i j)
    simp only [sub_add_cancel] at e
    have e1 := scale (nn _ fun j => se.fullRes i j) (e.trans (add_le_add
      (mul_le_mul_of_nonneg_left f' zero_le_two) (mul_le_mul_of_nonneg_left w' zero_le_two)))
    have e2 : Y ^ 2 * x ^ 2 ≤ Y ^ 2 := mul_le_of_le_one_right hY2 hx3
    refine e1.trans ?_
    linarith
  · have w := pre_ward V.legal hi
    rw [hNt, c3] at w
    have e1 := scale (nn _ fun j => N.fullRes i j) w
    refine e1.trans ?_
    linarith
  · have hO : SchedOK (Ex3 z T) ω ⟨n, hn⟩ := schedOK_stored ω _
    have hCom := (stageInS3 L h1 h2 h3 h4 V.buf).committed E hE V.off
    have e2 := sweep_A_change (P := z.P) (H := z.H) (i := i) z.facts.small hO V.buf hE V.off hCom hmleg
    have e3 := e2 hlate hn1 (hs1 hi)
    refine e3.trans ?_
    rw [hst, ← hxd, c2]
    refine (mul_le_mul_of_nonneg_left p2 k2).trans (mul_le_mul_of_nonneg_right ?_ hx0)
    have : sitC (refP k) * 1 ≤ sitC (refP k) * (2 * logK k + 17) := mul_le_mul_of_nonneg_left (by linarith) k2
    linarith
  · refine (abs_norm_sub_norm_le _ _).trans ?_
    have g1 := (hs2 i hi).2
    have g2 := (V.first_reset L h1 h2 h3 h4 hE (hs1 hi)).2
    have g3 := norm_add_le (N.siteA i - mid.siteA i) (mid.siteA i - se.siteA i)
    rw [sub_add_sub_cancel] at g3
    have g4 := g3.trans (add_le_add g1 g2)
    refine g4.trans ?_
    rw [hst, ← hxd, c2, ← mul_add]
    have g5 : budget3 z.H exp3 k.Cθ n + (budget3 z.H exp3 k.Cθ n + precBd z.H n) ≤ (2 * logK k + 17) * x := by
      linarith
    refine (mul_le_mul_of_nonneg_left g5 k2).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hx0

end

end Anderson3D.AugSweep
