import Anderson3D.MomRunReset
import Anderson3D.DensStageFreeze

/-!
# Start stage, terminal sites and quiet stages of the finished run

* `start_le_J_clear`: the first stage with `z_j ≥ z_m / 100` is at most `J_clear`; `zClock_J_ge`: `z_{J_clear} ≥ z_m / 2 - 1/3`.
* `run_zero_no_terminal`: no site is terminal at stage 0.
* `fin_terminal_step`, `fin_terminal_mark`: every site which becomes terminal in the finished run carries the installation
  mark of its stage. The hypotheses of `terminal_step` hold for every sample; no event is removed.
* `Leaf3`, `quiet_run`, `quiet_coupled`: if nothing is pending at stage `j₀` and no birth event occurs in the stages `j₀, …, n - 1`,
  then nothing is pending up to stage `n` and every active site is coupled; `quiet_mid` is the state after the first reset.
* `run_second_reset`: in such a stage the second half is one diagonal change with entries at most `t · budget3`.
-/

namespace Anderson3D.MomRun

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.Buf0 Anderson3D.Multiscale Anderson3D.GapC
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamAcc)
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry Anderson3D.AugSweep
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

/-! ## The start stage -/

lemma log_four_ge : (4 : ℝ) / 3 ≤ Real.log 4 := by
  have h := Real.log_two_gt_d9
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith

lemma abs_log_q (z : Hz k) : |Real.log z.P.q| ≤ 1 / 3 := by
  have h1 : 3 / 4 < z.P.q := k.hq_lo
  have h0 : 0 < z.P.q := z.P.hq0
  rw [abs_of_neg (Real.log_neg h0 z.P.hq_lt1), ← Real.log_inv]
  refine (Real.log_le_sub_one_of_pos (inv_pos.2 h0)).trans ?_
  have : z.P.q⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1.le
  norm_num at this ⊢; linarith

/-- **Lower bound for `J_clear`.** -/
theorem zClock_J_ge (z : Hz k) : z.H.zClock z.H.m / 2 - 1 / 3 ≤ z.H.zClock z.H.J_clear := by
  have h : z.H.zClock z.H.m / 2 - |Real.log z.P.q| ≤ z.H.zClock z.H.J_clear := z.H.hJ_z_ge
  linarith [abs_log_q z]

lemma zClock_final_ge (z : Hz k) : (4 : ℝ) / 3 ≤ z.H.zClock z.H.m := by
  have h0 : z.H.clock z.H.m ≤ 1 / 4 := by
    refine le_trans ?_ z.coreNum.h4
    unfold HorizonConfig.clock Replay.clockM
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one z.P.hq0.le z.P.hq_lt1.le (Nat.zero_le _))
      (Replay.lambdaSq_nonneg z.P.hq0 z.P.hq_lt1 z.H.hm_pos)
  refine log_four_ge.trans (Real.log_le_log (by norm_num) ?_)
  rw [le_div_iff₀ (z.H.clock_pos _)]; linarith

/-- **The start stage is a clearing stage**: if all stages before `j` have `z_i < z_m / 100`, then `j ≤ J_clear`. For
every horizon. -/
theorem start_le_J_clear (z : Hz k) {j : ℕ} (hj : ∀ i < j, z.H.zClock i < z.H.zClock z.H.m / 100) :
    j ≤ z.H.J_clear := by
  by_contra h
  linarith [hj z.H.J_clear (not_le.1 h), zClock_J_ge z, zClock_final_ge z]

/-- The first stage with `z_j ≥ z_m / 100` exists and is at most `J_clear`. -/
theorem exists_start (z : Hz k) : ∃ j, j ≤ z.H.J_clear ∧ z.H.zClock z.H.m / 100 ≤ z.H.zClock j ∧
    ∀ i < j, z.H.zClock i < z.H.zClock z.H.m / 100 := by
  classical
  have hex : ∃ j, z.H.zClock z.H.m / 100 ≤ z.H.zClock j :=
    ⟨z.H.J_clear, by linarith [zClock_J_ge z, zClock_final_ge z]⟩
  have hlt : ∀ i < Nat.find hex, z.H.zClock i < z.H.zClock z.H.m / 100 := fun i hi =>
    not_le.1 (Nat.find_min hex hi)
  exact ⟨Nat.find hex, start_le_J_clear z hlt, Nat.find_spec hex, hlt⟩

/-! ## The run -/

variable {z : Hz k} {T : StoredData z.I}
variable (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
  (h4 : JoinRow z T) (h5 : SecondNearRow z T)
  (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS)

section Marks

variable (hmid : ∀ ω s x, midCuts (RL3 z T) ω s x ⊆ G.dagCuts ω (.prelimReset s x))

/-- **No site is terminal at stage 0.** -/
theorem run_zero_no_terminal (ω : z.Om) (E : ℝ) :
    ((run3 L h1 h2 h3 h4 h5 G ω 0 (Nat.zero_le _)).state E).terminalSet = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  have h := (Finset.mem_filter.1 hx).2
  exact nomatch h

/-- **`terminal_step` on the finished run**, for every sample `ω`. -/
theorem fin_terminal_step (hord : ∀ s y, ordFail (RL3 z T) s y ⊆ G.ordNumFail s y) (ω : z.Om) (n : ℕ)
    (hn : n + 1 ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((fin3 L h1 h2 h3 h4 h5 G hmid ω (n + 1) hn).cuts : Set ℝ)) {v : Torus3D z.H.L}
    (hv : v ∈ ((fin3 L h1 h2 h3 h4 h5 G hmid ω (n + 1) hn).state E).terminalSet)
    (h0 : v ∉ ((fin3 L h1 h2 h3 h4 h5 G hmid ω n (Nat.le_of_succ_le hn)).state E).terminalSet) :
    Mark3 L h1 h2 h3 h4 h5 G hmid (n + 1) v ω := by
  have Pv := prov3 L h1 h2 h3 h4 h5 G hmid hord
  exact terminal_step (S0 := z.S0) (I := in3 L h1 h2 h3 h4 h5 G hmid) Pv.guard Pv.install
    Pv.rule.installSpecSmall
    (fun j _ _ => geoN5 z.H (by positivity : 0 ≤ 60 * (Freedman.BPar : ℝ)) j) ω n hn hE hc hv h0

/-- **Every terminal site carries a mark** of a stage at which it was installed. -/
theorem fin_terminal_mark (hord : ∀ s y, ordFail (RL3 z T) s y ⊆ G.ordNumFail s y) (ω : z.Om) {n : ℕ}
    (hn : n ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((fin3 L h1 h2 h3 h4 h5 G hmid ω n hn).cuts : Set ℝ)) {v : Torus3D z.H.L}
    (hv : v ∈ ((fin3 L h1 h2 h3 h4 h5 G hmid ω n hn).state E).terminalSet) :
    ∃ j, 0 < j ∧ j ≤ n ∧ Mark3 L h1 h2 h3 h4 h5 G hmid j v ω := by
  have Pv := prov3 L h1 h2 h3 h4 h5 G hmid hord
  exact terminal_late (S0 := z.S0) (I := in3 L h1 h2 h3 h4 h5 G hmid) Pv.guard Pv.install
    Pv.rule.installSpecSmall
    (fun j _ _ => geoN5 z.H (by positivity : 0 ≤ 60 * (Freedman.BPar : ℝ)) j) ω (Nat.zero_le n) hn hE hc hv
    (by rw [run_zero_terminal_empty (S0 := z.S0) (I := in3 L h1 h2 h3 h4 h5 G hmid) ω (Nat.zero_le _) E]
        exact Finset.notMem_empty v)

/-- Birth event of stage `s` at `y`: the energy-free event of a numerical failure of a first trial, or the spatial alarm.
The failures of the heat trials are not in it. -/
def Leaf3 (s : Fin z.H.m) (y : Torus3D z.H.L) (ω : z.Om) : Prop :=
  ω ∈ G.ordNumFail s y ∨ GapA.lateAlarm z.H k.KS s y ω

/-- The heat contract of the horizon with empty failure events. It gives the same run and is used to read off that no
heat failure enters the births of the sweep. -/
def ht0 : HeatProcessExecContract z.P z.H (PrivIx z.I) (PrivV z.I) (privSpace z.I) (privSite z.I)
    (core3 L h1 h2 h3 h4 h5 G).sw :=
  { ht3 L h1 h2 h3 h4 h5 G hmid with
    heatNumFail := fun _ _ => ∅
    heatNumFail_supp := fun _ _ _ _ _ => by simp
    heatNumFail_cyl := fun s y hs => by
      obtain ⟨α, i, A, C, Fail, a1, a2, -⟩ := (ht3 L h1 h2 h3 h4 h5 G hmid).heatNumFail_cyl s y hs
      exact ⟨α, i, A, C, Fail, a1, a2, Finset.empty_subset _⟩ }

/-- Births of the sweep for the inputs with empty heat failures: `prov3.guard` with `ht0`. -/
theorem guard0 (hord : ∀ s y, ordFail (RL3 z T) s y ⊆ G.ordNumFail s y) :
    RunSweepBirthProvenance z.P z.H z.S0 ((core3 L h1 h2 h3 h4 h5 G).inputs (ht0 L h1 h2 h3 h4 h5 G hmid))
      (geoGuard z.H (60 * (Freedman.BPar : ℝ))) (geoRf z.H) (geoRc z.H) :=
  (core3 L h1 h2 h3 h4 h5 G).guard_of_schedule (ht0 L h1 h2 h3 h4 h5 G hmid) (privFam z.I)
    (aPass3 k.Cin) stageSign
    (fun ω s _ E => sweepDec ((RL3 z T).sweep s) z.P.u z.P.v ω (runPair (RL3 z T) z.P.u z.P.v ω s.val) E)
    (fun ω s E => storedB2_sweepState (schedRunLocOK _ _ _ _ L.ok z.S0) (stageMap3 L h1 h2 h3 h4) k.C₁_pos
      z.facts.sharp (fun _ hc _ _ _ h => pin_noclear hc h) (fun _ _ => 1) G ω s _ _ _ _ E)
    (runSound_stored (schedRunLocOK _ _ _ _ L.ok z.S0) (stageMap3 L h1 h2 h3 h4) k.C₁_pos z.facts.sharp
      (fun _ hc _ _ _ h => pin_noclear hc h) (fun _ _ => 1) G (core3 L h1 h2 h3 h4 h5 G).CM z.S0
      (core3 L h1 h2 h3 h4 h5 G).hbuf0 (ht0 L h1 h2 h3 h4 h5 G hmid) h1)
    (runNumFailCharged_stored (schedRunLocOK _ _ _ _ L.ok z.S0) (stageMap3 L h1 h2 h3 h4) k.C₁_pos z.facts.sharp
      (fun _ hc _ _ _ h => pin_noclear hc h) (fun _ _ => 1) G (core3 L h1 h2 h3 h4 h5 G).CM z.S0
      (core3 L h1 h2 h3 h4 h5 G).hbuf0 (ht0 L h1 h2 h3 h4 h5 G hmid) hord) le_rfl k.hχ z.facts.birth

include hmid in
/-- **Nothing pending after the first reset**, if nothing was pending before the stage and no birth event occurs. -/
theorem quiet_mid (hord : ∀ s y, ordFail (RL3 z T) s y ⊆ G.ordNumFail s y) (ω : z.Om) (n : ℕ)
    (hn : n + 1 ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ))
    (hp : ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E).pendingSet = ∅)
    (hq : ∀ y, ¬ Leaf3 G ⟨n, hn⟩ y ω) :
    (execNextM (Ex3 z T) ω ⟨n, hn⟩ (run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E).pendingSet
      = ∅ := by
  have hoff := (run_stageView L h1 h2 h3 h4 h5 G ω n hn hE hc).off
  refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
  have key := guard0 L h1 h2 h3 h4 h5 G hmid hord ω n hn E y hE
  have e2 : runSweepOut z.P z.H z.S0 ((core3 L h1 h2 h3 h4 h5 G).inputs (ht0 L h1 h2 h3 h4 h5 G hmid)) ω n hn =
      preOut L h1 h2 h3 h4 G ω ⟨n, hn⟩ (run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)) :=
    Multiscale.MasterRepair3.runSweepOut_eq_famRun _ _ _ z.S0 (core3 L h1 h2 h3 h4 h5 G).hbuf0
      (ht0 L h1 h2 h3 h4 h5 G hmid) ω n hn
  have e1 := (core3 L h1 h2 h3 h4 h5 G).run_eq_famRun (ht0 L h1 h2 h3 h4 h5 G hmid) ω n (Nat.le_of_succ_le hn)
  have hleaf : ∀ y', ¬ birthLeaf z.P z.H ((core3 L h1 h2 h3 h4 h5 G).inputs (ht0 L h1 h2 h3 h4 h5 G hmid))
      ⟨n, hn⟩ y' ω := by
    rintro y' (h | h | h)
    · exact hq y' (Or.inl h)
    · exact absurd h (Finset.notMem_empty _)
    · exact hq y' (Or.inr h)
  rw [e2, preOut_cuts, preOut_state, e1] at key
  rcases key hoff hy with ⟨y', hy', -⟩ | ⟨y', -, hl⟩ | ⟨⟨y', -, hl⟩, -⟩
  · rw [show (((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).toStageExecAcc).state E).pendingSet = ∅
      from hp] at hy'
    exact absurd hy' (Finset.notMem_empty _)
  · exact hleaf y' hl
  · exact hleaf y' hl

include hmid in
/-- **The second half of a quiet stage of the run**: a diagonal change of the operator, entries at most
`t_{n+1} · budget3`, zero off the active sites. -/
theorem run_second_reset (hord : ∀ s y, ordFail (RL3 z T) s y ⊆ G.ordNumFail s y) (ω : z.Om) (n : ℕ)
    (hn : n + 1 ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ))
    (hp : ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E).pendingSet = ∅)
    (hq : ∀ y, ¬ Leaf3 G ⟨n, hn⟩ y ω) :
    let mid := execNextM (Ex3 z T) ω ⟨n, hn⟩ (run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E
    let N := (run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).state E
    N.activeSet = mid.activeSet ∧ N.pendingSet = ∅ ∧
      ∃ d : Torus3D z.H.L → ℂ, (∀ i ∉ mid.activeSet, d i = 0) ∧
        (∀ i, ‖d i‖ ≤ z.H.clock (n + 1) * budget3 z.H exp3 k.Cθ n) ∧
        N.fullOp = mid.fullOp + Matrix.diagonal d ∧
        N.fullRes - mid.fullRes = -(mid.fullRes * Matrix.diagonal d * N.fullRes) :=
  StageView.second_reset (run_stageView L h1 h2 h3 h4 h5 G ω n hn hE hc) L h1 h2 h3 h4 hE
    (quiet_mid L h1 h2 h3 h4 h5 G hmid hord ω n hn hE hc hp hq)

include hmid in
/-- **Nothing becomes pending** while no birth event occurs. -/
theorem quiet_run (hord : ∀ s y, ordFail (RL3 z T) s y ⊆ G.ordNumFail s y) (ω : z.Om) {j₀ n : ℕ}
    (hj : j₀ ≤ n) (hn : n ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω n hn).cuts : Set ℝ))
    (hp : ((run3 L h1 h2 h3 h4 h5 G ω j₀ (hj.trans hn)).state E).pendingSet = ∅)
    (hq : ∀ s : Fin z.H.m, j₀ ≤ s.val → s.val < n → ∀ y, ¬ Leaf3 G s y ω) :
    ((run3 L h1 h2 h3 h4 h5 G ω n hn).state E).pendingSet = ∅ := by
  induction n, hj using Nat.le_induction with
  | base => exact hp
  | succ n hj ih =>
    have hc' : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).cuts : Set ℝ) := fun h =>
      hc (run_cuts_le L h1 h2 h3 h4 h5 G ω (Nat.le_succ n) hn h)
    have h0 := ih (Nat.le_of_succ_le hn) hc' hp fun s a1 a2 => hq s a1 (by omega)
    exact (run_second_reset L h1 h2 h3 h4 h5 G hmid hord ω n hn hE hc h0 (hq ⟨n, hn⟩ hj (Nat.lt_succ_self n))).2.1

end Marks

/-- Nothing pending at a stage boundary: every active site is coupled. -/
theorem quiet_coupled (ω : z.Om) (n : ℕ) (hn : n ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω n hn).cuts : Set ℝ))
    (hp : ((run3 L h1 h2 h3 h4 h5 G ω n hn).state E).pendingSet = ∅) {i : Torus3D z.H.L}
    (hi : i ∈ ((run3 L h1 h2 h3 h4 h5 G ω n hn).state E).activeSet) :
    (((run3 L h1 h2 h3 h4 h5 G ω n hn).state E).site i).kind = .coupled := by
  have haux := (run3 L h1 h2 h3 h4 h5 G ω n hn).buf.2.aux E hE hc i
  have hk := (Finset.mem_filter.1 hi).2
  cases h : (((run3 L h1 h2 h3 h4 h5 G ω n hn).state E).site i).kind with
  | coupled => rfl
  | terminal => exact absurd h hk
  | auxiliary =>
    have : i ∈ ((run3 L h1 h2 h3 h4 h5 G ω n hn).state E).pendingSet :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hk, haux h⟩
    rw [hp] at this
    exact absurd this (Finset.notMem_empty _)

/-- **`terminal_step` for the assembled rows** of the run, without a hypothesis on the replay data. -/
theorem Rows.terminal_mark (R : Rows k) (z : Hz k) (ω : z.Om) {n : ℕ} (hn : n ≤ z.H.m) {E : ℝ}
    (hE : E ∈ Ioo z.P.u z.P.v) (hc : E ∉ ((repairedRun z.P z.H z.S0 (R.inp z) ω n hn).cuts : Set ℝ))
    {v : Torus3D z.H.L} (hv : v ∈ ((repairedRun z.P z.H z.S0 (R.inp z) ω n hn).state E).terminalSet) :
    ∃ j, 0 < j ∧ j ≤ n ∧ InstallMark z.P z.H z.S0 (R.inp z) (1 + 60 * (Freedman.BPar : ℝ)) j v ω :=
  fin_terminal_mark (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.dag z)
    (R.hDag z).mid (fun _ _ => Finset.Subset.refl _) ω hn hE hc hv

end

end Anderson3D.MomRun
