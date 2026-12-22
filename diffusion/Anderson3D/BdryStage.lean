import Anderson3D.BdryRoot
import Anderson3D.BdryLegal
import Anderson3D.DensSum

/-!
# Boundary values, step (11), part 10: ONE WHOLE STAGE of the run of the finished proof

* `budget_small` : the displacement bound of both resets is at most `c_r / 2` (from the rooms).
* `commit_green_shift` : commit and second reset of a commit family.
* `run_green_step` : in stage `n` of the honest run `run3` every entry of the full inverse, at two sites
  active after the stage and without a planned flip in this stage, moves by at most `greenStep z n`.
* `greenStep_le`, `run_green_step_clock` : `greenStep z n ≤ greenK k · t_n ^ (exp3/2)`. The constant
  `greenK k` is a function of the constants `k`, chosen before the disorder, the horizon and the volume.

The only row besides those of the finished proof is `SweepGreenRow`; it is a theorem
(`exists_sweepGreenRow`) for constants `k` with a smaller clock condition.
-/

namespace Anderson3D.Bdry

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.StageTrans
open Anderson3D.SweepReset Anderson3D.GapCLegal Anderson3D.OrdinaryTile Anderson3D.GapCRow
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0 Anderson3D.GapBIn
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular FamAcc famRun famStep)
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open AndersonTools

noncomputable section

section Generic

variable {P : ScaleParams} {H : HorizonConfig P} {X : Type} {V : X → Type} {I : Incl P} {π : Par}
  {Qm : FamPred H X V} {C_ord c_o : ℝ} {ε : ℕ → ℝ}

/-- Survivors of the commit are active before it. -/
lemma commitOfData_active {η : Torus3D H.L → Bool} {s : ℕ} (pre : StageTransitionOutput P H η s)
    (D : GapC.CommitStepData P H η s pre) {E : ℝ} {x : Torus3D H.L}
    (hx : x ∈ ((GapC.commitOfData pre D).nextState E).activeSet) : x ∈ (pre.nextState E).activeSet :=
  (applySimultaneousCommit_site_surv (pre.nextState E) P.σ η (D.V_del E) (D.failPending E) (x := x) hx).1

/-- **Commit and second reset** of a commit family, for every pair of survivors. -/
theorem commit_green_shift (hNum : InstallNumerics P H (stdScales H C_ord c_o)) (h4 : H.clock 0 ≤ 1 / 4)
    (hR : ∀ s, AllRooms P H I π s (ε s)) (D : CommitFamily3 I π C_ord c_o Qm ε)
    (ω : FullOmega H.L H.m X V) (s : Fin H.m) (hclear : s.val + 1 ≤ H.J_clear)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (hb : bufMidC I π C_ord c_o Qm (s.val + 1) ω pre.nextState pre.stageCuts) {E : ℝ}
    (hE : E ∈ Ioo P.u P.v) {Co : ℝ} (hε : ε s ≤ P.c_r / 2)
    (N : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val)
    (hN : N = GapC.commitOfData pre (commitStep3 hNum h4 hR D ω s hclear pre hb))
    (hrow : Nonempty (CommitRows P H (fullOmegaTrueSign ω) (pre.nextState E) ((D ω s hclear pre hb).V E)
      ((D ω s hclear pre hb).F E) (fun _ => True) Co))
    (hn : E ∉ (N.stageCuts : Set ℝ)) {i j : Torus3D H.L} (hi : i ∈ (N.nextState E).activeSet)
    (hj : j ∈ (N.nextState E).activeSet) :
    (i ∈ (pre.nextState E).activeSet ∧ j ∈ (pre.nextState E).activeSet) ∧
    ‖(N.nextState E).fullRes i j - (pre.nextState E).fullRes i j‖ ≤
      commitC P Co * (pre.nextState E).t ^ (Freedman.sPar / 2) + resetC P * ε s := by
  subst hN
  refine ⟨⟨commitOfData_active _ _ hi, commitOfData_active _ _ hj⟩, ?_⟩
  set C := D ω s hclear pre hb with hC
  have hn' : E ∉ (C.cuts : Set ℝ) := hn
  have hnp : E ∉ (pre.stageCuts : Set ℝ) := fun h => hn' (C.cuts_sup h)
  have hm := (hb.1.1 E hE hnp).1
  have hleg := ((commitStep3 hNum h4 hR D ω s hclear pre hb).hlegal E hE hn).2
  set Z := applySimultaneousCommit (pre.nextState E) P.σ (fullOmegaTrueSign ω) (C.V E) (C.F E) with hZ
  have hiZ : i ∈ Z.activeSet := hi
  have hjZ : j ∈ Z.activeSet := hj
  let zz := secondResetZ (P := P) (H := H) C.b (fullOmegaTrueSign ω) (pre.nextState E) (C.V E) (C.F E)
  obtain ⟨K, R_F, C_inv, J, hθ, -, -⟩ := C.core E hE hn'
  have hz : ‖zz‖ ≤ ε s := (preCommitAnalytic_of_buffered (Bf_ord P H I π) (BfMid_ord P H I π)
    (BfMid_nested_Bf P H I π (s + 1)) hm.buf K J (fun i => C.rs E i.1) (C.rs_near E hE hn')).hz₂.trans hθ
  have h1 := reset_green_legal (H := H) Z K.hTT_comm zz _ hleg (hz.trans hε) hz hiZ hjZ
  obtain ⟨R⟩ := hrow
  have h2 := commit_green_change R hiZ hjZ
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h2).trans (add_comm _ _).le)

/-- The first reset of an abstract stored run. -/
lemma next_green {D : ExecDataM P H X V} {ω : FullOmega H.L H.m X V} {s : Fin H.m}
    {st : ℝ → GlobalStageState H.L} {E e₀ : ℝ} {i j : Torus3D H.L}
    (hTT : IsUnit (termBlockReal (execSweepStateM D ω s st E)).det)
    (hleg : LegalStageBoundary P H (fullOmegaTrueSign ω) (execNextM D ω s st E))
    (hz : ‖execZM D ω s st E‖ ≤ e₀) (hε : e₀ ≤ P.c_r / 2)
    (hi : i ∈ (execNextM D ω s st E).activeSet) (hj : j ∈ (execNextM D ω s st E).activeSet) :
    ‖(execNextM D ω s st E).fullRes i j - (execSweepStateM D ω s st E).fullRes i j‖ ≤ resetC P * e₀ :=
  reset_green_legal (H := H) (execSweepStateM D ω s st E) hTT (execZM D ω s st E) _ hleg (hz.trans hε) hz
    hi hj

end Generic

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}
  {z : Hz k} {T : StoredData z.I}

/-- The displacement bound of the resets is at most half of the lower bound of the records. -/
theorem budget_small (z : Hz k) (s : ℕ) : budget3 z.H exp3 k.Cθ s + precBd z.H s ≤ z.P.c_r / 2 := by
  have r1 := (z.facts.rooms s).sweep.c_r
  have r2 := (z.facts.rooms s).commit.c_r
  have r3 := (z.facts.rooms (s + 1)).sweep.c_r
  have r4 := (z.facts.rooms (s + 1)).commit.c_r
  have hI := z.Ic.hcr
  have hc : z.P.c_r = stage0mR (bandDelta z.P.u z.P.v) / 2 := rfl
  have u1 : (Bf z.P z.H z.Ic k.π).c_r s ≤ stage0mR (bandDelta z.P.u z.P.v) := lin_le_down hI (k.π.main.pos s).le
  have u2 : z.P.c_r ≤ (Bf z.P z.H z.Ic k.π).c_r (s + 1 + 1) := le_lin_down hI (k.π.main.le_one _)
  have hq := k.hq_lo
  have t0 := z.H.clock_pos s
  have t1 := z.H.clock_pos (s + 1)
  have t2 := z.H.clock_pos (s + 1 + 1)
  have e1 : z.H.clock (s + 1) = k.q * z.H.clock s := z.H.clock_succ s
  have e2 : z.H.clock (s + 1 + 1) = k.q * z.H.clock (s + 1) := z.H.clock_succ (s + 1)
  have hle : z.H.clock (s + 1) ≤ z.H.clock s := clock_succ_le z.H s
  have h4 : z.H.clock s ≤ 1 / 4 := (GapC.clock_le_zero z.H s).trans z.facts.quarter
  have hp : ∀ t : ℝ, 0 ≤ t → t ≤ z.H.clock s → t ^ (5000 : ℕ) ≤ z.H.clock s / 16 := by
    intro t ht hts
    have h5 : t ^ (5000 : ℕ) = t * t ^ 2 * t ^ (4997 : ℕ) := by rw [← pow_succ', ← pow_add]
    have h6 : t ^ (4997 : ℕ) ≤ 1 := pow_le_one₀ ht (by linarith)
    have h7 : 0 ≤ t * t ^ 2 := by positivity
    have h8 : t ^ 2 ≤ 1 / 16 := by nlinarith
    rw [h5]
    nlinarith
  have hprec : precBd z.H s ≤ z.H.clock s := by
    unfold precBd
    linarith [hp _ t0.le le_rfl, hp _ t1.le hle]
  have hC8 : 8 ≤ k.Cθ := by
    have h := k.h8
    have h5 : Real.sqrt k.q ≤ 1 := Real.sqrt_le_one.2 k.hq_lt1.le
    nlinarith [k.hCθ]
  have hlog : 1 / 2 ≤ Real.log (2 / z.H.clock (s + 1 + 1)) := by
    have h1 : Real.log 2 ≤ Real.log (2 / z.H.clock (s + 1 + 1)) := by
      refine Real.log_le_log (by norm_num) ?_
      rw [le_div_iff₀ t2]
      linarith [z.H.clock_le_one (s + 1 + 1)]
    linarith [Real.log_two_gt_d9]
  have hpow : z.H.clock (s + 1 + 1) ≤ z.H.clock (s + 1 + 1) ^ exp3 := by
    have h := Real.rpow_le_rpow_of_exponent_ge t2 (z.H.clock_le_one _) exp3_le_one
    rwa [Real.rpow_one] at h
  have hb2 : z.H.clock s ≤ budget3 z.H exp3 k.Cθ (s + 1) := by
    unfold budget3
    have h1 : z.H.clock (s + 1 + 1) * (1 / 2) ≤
        z.H.clock (s + 1 + 1) ^ exp3 * Real.log (2 / z.H.clock (s + 1 + 1)) :=
      mul_le_mul hpow hlog (by norm_num) (t2.le.trans hpow)
    have h2 := mul_le_mul hC8 h1 (by positivity) (by linarith)
    refine le_trans ?_ h2
    rw [e2, e1]
    nlinarith
  linarith

/-- The bound for the change of the Green entries in stage `n`. -/
def greenStep (z : Hz k) (n : ℕ) : ℝ :=
  sweepC z.P * z.H.clock n ^ Freedman.sPar +
    resetC z.P * (budget3 z.H exp3 k.Cθ n + precBd z.H n) +
    (commitC z.P (cOut z.P k.C₅) * z.H.clock (n + 1) ^ (Freedman.sPar / 2) +
      resetC z.P * budget3 z.H exp3 k.Cθ n)

section Run

variable (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
  (h4 : JoinRow z T) (h5 : SecondNearRow z T)
  (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS)

/-- **Sweep and first reset of the stored run.** -/
theorem mid_green_step (hSw : SweepGreenRow z T) (L : LocalRow z T) (h1 : SoundRow z T)
    (h2 : RetryRow z T) (h3 : FirstNearRow z T)
    (h4 : JoinRow z T) {ω : z.Om} {s : Fin z.H.m} {st_in : ℝ → GlobalStageState z.H.L}
    {prevCuts : Finset ℝ} (hin : Buf3 z T s.val ω st_in prevCuts) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hn : E ∉ (execCutsM (Ex3 z T) ω s st_in prevCuts : Set ℝ)) {i j : Torus3D z.H.L}
    (hi : i ∈ (execNextM (Ex3 z T) ω s st_in E).activeSet)
    (hj : j ∈ (execNextM (Ex3 z T) ω s st_in E).activeSet)
    (hsi : planSign ω s i = planSign ω (s + 1) i) (hsj : planSign ω s j = planSign ω (s + 1) j) :
    (i ∈ (st_in E).activeSet ∧ j ∈ (st_in E).activeSet) ∧
    ‖(execNextM (Ex3 z T) ω s st_in E).fullRes i j - (st_in E).fullRes i j‖ ≤
      sweepC z.P * z.H.clock s ^ Freedman.sPar +
        resetC z.P * (budget3 z.H exp3 k.Cθ s + precBd z.H s) := by
  have hi' := mem_next_iff.1 hi
  have hj' := mem_next_iff.1 hj
  refine ⟨⟨activeSet_sweepEndM_subset _ _ _ _ hi', activeSet_sweepEndM_subset _ _ _ _ hj'⟩, ?_⟩
  have hnp := mem_execCuts_of_prev hn
  have hA := hSw ω s st_in prevCuts hin E hE hn i hi' j hj' hsi hsj
  have hmid := stageMap3 L h1 h2 h3 h4 ω s st_in prevCuts hin
  have hleg : LegalStageBoundary z.P z.H (fullOmegaTrueSign ω) (execNextM (Ex3 z T) ω s st_in E) :=
    (hmid.1.1 E hE hn).1.buf.legal
  have hD : RunLocOK (RL3 z T) z.P.u z.P.v := schedRunLocOK _ _ _ _ L.ok z.S0
  have hTT := termBlock_storedExec (rad := (stdRad z.H k.Kr ·.val)) hD hin.2.rest.1 hE
    (hin.1.2.energy E hE hnp) hn
  have hz0 : 0 ≤ budget3 z.H exp3 k.Cθ s + precBd z.H s :=
    add_nonneg (budget3_nonneg z s) (precBd_nonneg z.H s)
  have hz : ‖execZM (Ex3 z T) ω s st_in E‖ ≤ budget3 z.H exp3 k.Cθ s + precBd z.H s :=
    (pi_norm_le_iff_of_nonneg hz0).2 fun x => root_small L h1 h2 h3 h4 hin hE hn x
  have hB := next_green (P := z.P) (H := z.H) hTT hleg hz (budget_small z s) hi hj
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hB hA).trans (add_comm _ _).le)

/-- The rows of the commit of the run. -/
lemma commitF3_rows (ω : z.Om) (s : Fin z.H.m) (hcl : s.val + 1 ≤ z.H.J_clear)
    (pre : StageTransitionOutput z.P z.H (fullOmegaTrueSign ω) s.val)
    (hm : BufMid3 z T (s.val + 1) ω pre.nextState pre.stageCuts) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hn : E ∉ (((commitF3 L h5) ω s hcl pre hm).cuts : Set ℝ)) :
    Nonempty (CommitRows z.P z.H (fullOmegaTrueSign ω) (pre.nextState E)
      (((commitF3 L h5) ω s hcl pre hm).V E) (((commitF3 L h5) ω s hcl pre hm).F E) (fun _ => True)
      (cOut z.P k.C₅)) := by
  have hD : RunLocOK (RL3 z T) z.P.u z.P.v := schedRunLocOK _ _ _ _ L.ok z.S0
  have hC : (0 : ℝ) ≤ k.C₅ := le_trans (by norm_num) k.h5
  obtain ⟨g1, g2, g3, -⟩ := GapCCore.commitRun_fields exp3_le k.hCθ.le (k.core z.σ z.hσ0 z.hσ_lt)
    z.coreNum hC hD k.B0 h5 ω s hcl pre hm
  rw [show ((commitF3 L h5) ω s hcl pre hm).V = _ from g2,
    show ((commitF3 L h5) ω s hcl pre hm).F = _ from g3]
  exact commitRows_of_buf z.coreNum.num z.coreNum.h4 (z.coreNum.entry _) hcl (z.coreNum.small _)
    (z.coreNum.tail _) hm (GapCCore.recConst_run hD hm.2.rest.1) hC g1 hE (by exact_mod_cast hn)

/-- **The Green increments of one whole stage of the finished run** (sweep, first reset, commit, second
reset). -/
theorem run_green_step (hSw : SweepGreenRow z T) (ω : z.Om) (n : ℕ) (hn : n + 1 ≤ z.H.m) {E : ℝ}
    (hE : E ∈ Ioo z.P.u z.P.v) (hc : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ))
    {i j : Torus3D z.H.L} (hi : i ∈ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).state E).activeSet)
    (hj : j ∈ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).state E).activeSet)
    (hsi : planSign ω n i = planSign ω (n + 1) i) (hsj : planSign ω n j = planSign ω (n + 1) j) :
    (i ∈ ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E).activeSet ∧
      j ∈ ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E).activeSet) ∧
    ‖((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).state E).fullRes i j -
      ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E).fullRes i j‖ ≤ greenStep z n := by
  let s : Fin z.H.m := ⟨n, hn⟩
  let acc : FamAcc (Buf3 z T) ω s.val := run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)
  have hr0 := resetC_nonneg z.P
  have hb0 := budget3_nonneg z s
  have hmidS : ∀ {E : ℝ}, E ∈ Ioo z.P.u z.P.v →
      E ∉ ((preOut L h1 h2 h3 h4 G ω s acc).stageCuts : Set ℝ) →
      ∀ i' ∈ ((preOut L h1 h2 h3 h4 G ω s acc).nextState E).activeSet,
      ∀ j' ∈ ((preOut L h1 h2 h3 h4 G ω s acc).nextState E).activeSet,
      planSign ω s i' = planSign ω (s + 1) i' → planSign ω s j' = planSign ω (s + 1) j' →
      (i' ∈ (acc.state E).activeSet ∧ j' ∈ (acc.state E).activeSet) ∧
      ‖((preOut L h1 h2 h3 h4 G ω s acc).nextState E).fullRes i' j' - (acc.state E).fullRes i' j'‖ ≤
        sweepC z.P * z.H.clock s ^ Freedman.sPar +
          resetC z.P * (budget3 z.H exp3 k.Cθ s + precBd z.H s) := by
    intro E hE hcp i' hi' j' hj' a1 a2
    rw [preOut_state] at hi' hj' ⊢
    rw [preOut_cuts] at hcp
    exact mid_green_step hSw L h1 h2 h3 h4 (ω := ω) (s := s) (st_in := acc.state) (prevCuts := acc.cuts)
      acc.buf hE hcp hi' hj' a1 a2
  have key : ∀ N : StageTransitionOutput z.P z.H (fullOmegaTrueSign ω) s.val,
      famStep (core3 L h1 h2 h3 h4 h5 G).X.toFamSweep (core3 L h1 h2 h3 h4 h5 G).CM ω s acc = N →
      E ∉ (N.stageCuts : Set ℝ) → i ∈ (N.nextState E).activeSet → j ∈ (N.nextState E).activeSet →
      (i ∈ (acc.state E).activeSet ∧ j ∈ (acc.state E).activeSet) ∧
      ‖(N.nextState E).fullRes i j - (acc.state E).fullRes i j‖ ≤ greenStep z s := by
    intro N hN hc hi hj
    have hcm : 0 ≤ commitC z.P (cOut z.P k.C₅) :=
      commitC_nonneg (le_max_of_le_right (by positivity))
    have hcp0 := mul_nonneg hcm (Real.rpow_nonneg (z.H.clock_pos (s + 1)).le (Freedman.sPar / 2))
    have hrb := mul_nonneg hr0 hb0
    by_cases hcl : s.val + 1 ≤ z.H.J_clear
    · rw [famStep_clear L h1 h2 h3 h4 h5 G ω s acc hcl] at hN
      subst hN
      have hbm := preOut_mid L h1 h2 h3 h4 G ω s acc
      have hcC : E ∉ ((commitF3 L h5 ω s hcl _ hbm).cuts : Set ℝ) := hc
      have hcp : E ∉ ((preOut L h1 h2 h3 h4 G ω s acc).stageCuts : Set ℝ) := fun h =>
        hc ((commitF3 L h5 ω s hcl _ hbm).cuts_sup h)
      have hε : budget3 z.H exp3 k.Cθ s ≤ z.P.c_r / 2 := by
        linarith [budget_small z s, precBd_nonneg z.H s]
      obtain ⟨⟨hip, hjp⟩, hB⟩ := commit_green_shift (P := z.P) (H := z.H) z.coreNum.num z.coreNum.h4 z.coreNum.rooms
        (commitF3 L h5) ω s hcl (preOut L h1 h2 h3 h4 G ω s acc) hbm hE hε
        (comOut L h1 h2 h3 h4 h5 G ω s acc hcl) rfl
        (commitF3_rows L h5 ω s hcl _ hbm hE hcC) hc hi hj
      have hbuf := (hbm.1.1 E hE hcp).1.buf
      have ht : ((preOut L h1 h2 h3 h4 G ω s acc).nextState E).t = z.H.clock (s + 1) := by
        rw [hbuf.legal.t_eq, hbuf.stage_eq]
      rw [ht] at hB
      obtain ⟨hA0, hA⟩ := hmidS hE hcp i hip j hjp hsi hsj
      exact ⟨hA0, (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        ((add_le_add hB hA).trans (add_comm _ _).le)⟩
    · rw [famStep_noclear L h1 h2 h3 h4 h5 G ω s acc hcl] at hN
      subst hN
      obtain ⟨hA0, hA⟩ := hmidS hE hc i hi j hj hsi hsj
      refine ⟨hA0, hA.trans ?_⟩
      unfold greenStep
      linarith
  exact key _ rfl hc hi hj

/-- **The sum over stages**: from stage `n` to stage `m` the Green entry of two sites which are active at
stage `m` and have no planned flip in the stages `n, …, m - 1` moves by at most the sum of `greenStep`. -/
theorem run_green_sum (hSw : SweepGreenRow z T) (ω : z.Om) {n : ℕ} (m : ℕ) (hnm : n ≤ m) (hm : m ≤ z.H.m)
    {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : ∀ (l : ℕ) (hl : l ≤ z.H.m), l ≤ m → E ∉ ((run3 L h1 h2 h3 h4 h5 G ω l hl).cuts : Set ℝ))
    {i j : Torus3D z.H.L} (hi : i ∈ ((run3 L h1 h2 h3 h4 h5 G ω m hm).state E).activeSet)
    (hj : j ∈ ((run3 L h1 h2 h3 h4 h5 G ω m hm).state E).activeSet)
    (hsi : ∀ l, n ≤ l → l < m → planSign ω l i = planSign ω (l + 1) i)
    (hsj : ∀ l, n ≤ l → l < m → planSign ω l j = planSign ω (l + 1) j) :
    ‖((run3 L h1 h2 h3 h4 h5 G ω m hm).state E).fullRes i j -
      ((run3 L h1 h2 h3 h4 h5 G ω n (hnm.trans hm)).state E).fullRes i j‖ ≤
      ∑ l ∈ Finset.Ico n m, greenStep z l := by
  induction m, hnm using Nat.le_induction with
  | base => rw [Finset.Ico_self, Finset.sum_empty, sub_self, norm_zero]
  | succ m hnm ih =>
    obtain ⟨⟨a1, a2⟩, a3⟩ := run_green_step L h1 h2 h3 h4 h5 G hSw ω m hm hE (hc _ hm le_rfl) hi hj
      (hsi m hnm (Nat.lt_succ_self m)) (hsj m hnm (Nat.lt_succ_self m))
    have h := ih (Nat.le_of_succ_le hm) (fun l hl hlm => hc l hl (hlm.trans (Nat.le_succ m))) a1 a2
      (fun l h1 h2 => hsi l h1 (h2.trans (Nat.lt_succ_self m)))
      (fun l h1 h2 => hsj l h1 (h2.trans (Nat.lt_succ_self m)))
    rw [Finset.sum_Ico_succ_top hnm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add a3 h).trans (add_comm _ _).le)

end Run

/-! ## Uniform constants -/

/-- The band with the constants of `k`; no disorder, horizon or volume. -/
abbrev refP (k : Consts3 ha hab hb) : ScaleParams :=
  bandRef ha hab hb k.q k.hq_lo k.hq_lt1 4096 (by norm_num)

/-- Constant of the budget as a power. -/
def logK (k : Consts3 ha hab hb) : ℝ := k.Cθ * logConst exp3

/-- **The constant of the Green increments of one stage.** -/
def greenK (k : Consts3 ha hab hb) : ℝ :=
  sweepC (refP k) + commitC (refP k) (cOut (refP k) k.C₅) + resetC (refP k) * (2 * logK k + 16)

lemma greenK_nonneg (k : Consts3 ha hab hb) : 0 ≤ greenK k := by
  have h1 := sweepC_nonneg (refP k)
  have h2 := resetC_nonneg (refP k)
  have h3 : 0 ≤ commitC (refP k) (cOut (refP k) k.C₅) := commitC_nonneg (le_max_of_le_right (by positivity))
  have h4 : 0 ≤ logK k := mul_nonneg k.hCθ.le (logConst_pos exp3_pos).le
  unfold greenK; positivity

/-- **`greenStep` is a constant times a positive power of the clock.** -/
theorem greenStep_le (z : Hz k) (n : ℕ) : greenStep z n ≤ greenK k * z.H.clock n ^ (exp3 / 2) := by
  have c1 : sweepC z.P = sweepC (refP k) := rfl
  have c2 : resetC z.P = resetC (refP k) := rfl
  have c3 : commitC z.P (cOut z.P k.C₅) = commitC (refP k) (cOut (refP k) k.C₅) := rfl
  have t0 := z.H.clock_pos n
  have t1 := z.H.clock_pos (n + 1)
  have l0 := z.H.clock_le_one n
  have hle : z.H.clock (n + 1) ≤ z.H.clock n := clock_succ_le z.H n
  have hx := half_pos exp3_pos
  have h1 := sweepC_nonneg (refP k)
  have h2 := resetC_nonneg (refP k)
  have h3 : 0 ≤ commitC (refP k) (cOut (refP k) k.C₅) := commitC_nonneg (le_max_of_le_right (by positivity))
  set x := z.H.clock n ^ (exp3 / 2) with hxd
  have p1 : z.H.clock n ^ Freedman.sPar ≤ x :=
    Real.rpow_le_rpow_of_exponent_ge t0 l0 (by unfold exp3 Freedman.aStarPar Freedman.sPar; norm_num)
  have p2 : z.H.clock (n + 1) ^ (Freedman.sPar / 2) ≤ x :=
    (Real.rpow_le_rpow t1.le hle (by unfold Freedman.sPar; norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_ge t0 l0 (by unfold exp3 Freedman.aStarPar Freedman.sPar; norm_num))
  have p3 : ∀ t : ℝ, 0 ≤ t → t ≤ z.H.clock n → t ^ (5000 : ℕ) ≤ x := fun t ht hts => by
    refine (pow_le_pow_left₀ ht hts _).trans ?_
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge t0 l0 ?_
    have := exp3_le_one
    norm_num; linarith
  have p4 : budget3 z.H exp3 k.Cθ n ≤ logK k * x := logBudget z.H k.hCθ.le exp3_pos n t1 hle
  have p5 : precBd z.H n ≤ 16 * x := by
    unfold precBd
    linarith [p3 _ t0.le le_rfl, p3 _ t1.le hle]
  have q1 := mul_le_mul_of_nonneg_left p1 h1
  have q2 := mul_le_mul_of_nonneg_left p2 h3
  have q3 := mul_le_mul_of_nonneg_left (add_le_add p4 p5) h2
  have q4 := mul_le_mul_of_nonneg_left p4 h2
  unfold greenStep greenK
  rw [c1, c2, c3]
  linarith

/-- **Tail of the sum over stages**: geometric in the first stage, uniform in the last one, the horizon and
the volume. -/
theorem greenStep_sum_le (z : Hz k) (n m : ℕ) :
    ∑ l ∈ Finset.Ico n m, greenStep z l ≤ greenK k / (1 - sumRho k) * sumRho k ^ n := by
  have hρ := sumRho_pos k
  have hρ1 := sumRho_lt_one k
  calc ∑ l ∈ Finset.Ico n m, greenStep z l ≤ ∑ l ∈ Finset.Ico n m, greenK k * sumRho k ^ l :=
        Finset.sum_le_sum fun l _ => (greenStep_le z l).trans
          (mul_le_mul_of_nonneg_left (clock_rpow_le z l) (greenK_nonneg k))
    _ = greenK k * ∑ l ∈ Finset.Ico n m, sumRho k ^ l := (Finset.mul_sum _ _ _).symm
    _ ≤ greenK k * (sumRho k ^ n / (1 - sumRho k)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hρ.le hρ1) (greenK_nonneg k)
    _ = _ := by ring

end

end Anderson3D.Bdry
