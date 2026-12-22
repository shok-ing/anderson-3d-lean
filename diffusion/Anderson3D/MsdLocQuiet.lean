import Anderson3D.MsdLocState
import Anderson3D.MomRunMarks
import Anderson3D.AugRunAlarm

/-!
# The two resets of a stage of the run, at one energy

Moment proof, step 14, for the finished run.

* **`mid_quiet_at`**: if nothing is pending before the stage and no first trial of the stage is exceptional at the energy `E` (`badAt`), then
  nothing is pending after the first reset. Only events at this energy are used, not the energy-free birth events of `quiet_mid`.
* **`run_two_resets`**: then both resets have the form `h' = h + mid h h' z` with small diagonals `z`, and nothing is pending after the stage.
-/

namespace Anderson3D.MomRun

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.Buf0 Anderson3D.Multiscale Anderson3D.GapC
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry Anderson3D.AugSweep Anderson3D.Msd
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb} {z : Hz k} {T : StoredData z.I}

/-- If nothing is pending and every tile is accepted, nothing is pending after the first reset. -/
lemma execM_quiet {P : ScaleParams} {H : HorizonConfig P} {X : Type} {V : X → Type} (D : ExecDataM P H X V)
    (ω : FullOmega H.L H.m X V) (s : Fin H.m) (st : ℝ → GlobalStageState H.L) (E : ℝ) (hp : (st E).pendingSet = ∅)
    (hacc : ∀ j (hj : j < (D.sched s).order.length), (D.dec ω s st E (D.sched s).order[j]).accept = true) :
    (execNextM D ω s st E).pendingSet = ∅ := by
  unfold execNextM
  rw [execNextWith_pendingSet]
  refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
  rcases execM_pending_guard D ω s st E y hy with ⟨y', hy', -⟩ | ⟨i, hi, -⟩
  · rw [hp] at hy'
    exact Finset.notMem_empty _ hy'
  · obtain ⟨hr, j, hj, e⟩ := sweepRunM_failed (D.sched s) ω (D.dec ω s st E) (st E) i hi
    subst e
    rw [hacc j hj] at hr
    exact Bool.false_ne_true hr.symm

/-- **Nothing pending after the first reset**, from the events at the energy `E` only. -/
theorem mid_quiet_at (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T) (h4 : JoinRow z T)
    (h5 : SecondNearRow z T) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om) (n : ℕ)
    (hn : n + 1 ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ))
    (hp : ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E).pendingSet = ∅)
    (hq : ∀ j (hj : j < (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order.length),
      ω ∉ badAt (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩ j hj (runAcc3 L h1 h2 h3 h4 h5 G n hn E j)) :
    (execNextM (Ex3 z T) ω ⟨n, hn⟩ (run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E).pendingSet = ∅ := by
  refine execM_quiet (Ex3 z T) ω ⟨n, hn⟩ _ E hp fun j hj => ?_
  have hj' : j < (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order.length := hj
  exact runAccept_of_not_badAt L h1 h2 h3 h4 h5 G n hn hE hc j hj' (hq j hj')

/-- **Both resets of a quiet stage**, for the kernels `√t G`. -/
theorem run_two_resets (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T) (h4 : JoinRow z T)
    (h5 : SecondNearRow z T) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om) (n : ℕ)
    (hn : n + 1 ≤ z.H.m) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hc : E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ))
    (hp : ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E).pendingSet = ∅)
    (hq : ∀ j (hj : j < (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order.length),
      ω ∉ badAt (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩ j hj (runAcc3 L h1 h2 h3 h4 h5 G n hn E j)) :
    let st := (run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state
    let se := execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E
    let md := execNextM (Ex3 z T) ω ⟨n, hn⟩ st E
    let N := (run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).state E
    N.pendingSet = ∅ ∧ md.activeSet = se.activeSet ∧ N.activeSet = se.activeSet ∧ md.t = z.H.clock (n + 1) ∧
      N.t = z.H.clock (n + 1) ∧
      (∃ y : Torus3D z.H.L → ℂ, (∀ i, ‖y i‖ ≤ Real.sqrt (z.H.clock (n + 1)) * (budget3 z.H exp3 k.Cθ n + precBd z.H n)) ∧
        ∀ i j, rawG md i j = rawG se i j + mid (rawG se) (rawG md) y i j) ∧
      ∃ y : Torus3D z.H.L → ℂ, (∀ i, ‖y i‖ ≤ Real.sqrt (z.H.clock (n + 1)) * budget3 z.H exp3 k.Cθ n) ∧
        ∀ i j, rawG N i j = rawG md i j + mid (rawG md) (rawG N) y i j := by
  intro st se md N
  have V := run_stageView L h1 h2 h3 h4 h5 G ω n hn hE hc
  have hmq := mid_quiet_at L h1 h2 h3 h4 h5 G ω n hn hE hc hp hq
  obtain ⟨hleg, hmt⟩ := V.mid_legal L h1 h2 h3 h4 hE
  obtain ⟨hNA, hNp, d₂, q1, q2, -, q4⟩ := StageView.second_reset V L h1 h2 h3 h4 hE hmq
  obtain ⟨d₁, p1, p2, -, p4⟩ := StageView.first_reset_diag V L h1 h2 h3 h4 hE
  have hset : se.t = z.H.clock (n + 1) := rfl
  have hmA : md.activeSet = se.activeSet := Finset.ext fun i => mem_next_iff
  have hNt : N.t = md.t := V.legal.t_eq.trans (by
    have e : N.stage = n + 1 := (run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).legal E hE hc |>.1
    rw [e, hmt])
  have ht := z.H.clock_pos (n + 1)
  have hmt' : md.t = z.H.clock (n + 1) := hmt
  have a1 : ∀ i j, rawG md i j = rawG se i j + mid (rawG se) (rawG md) (fun x => -d₁ x / (Real.sqrt se.t : ℂ)) i j :=
    rawG_diag (M := se) (N := md) ht (hmt'.trans hset.symm) hmA p1 p4
  have a2 : ∀ i j, rawG N i j = rawG md i j + mid (rawG md) (rawG N) (fun x => -d₂ x / (Real.sqrt md.t : ℂ)) i j :=
    rawG_diag (M := md) (N := N) (by rw [hmt']; exact ht) hNt hNA q1 q4
  rw [hset] at a1
  rw [hmt'] at a2
  exact ⟨hNp, hmA, hNA.trans hmA, hmt', hNt.trans hmt', ⟨fun x => -d₁ x / (Real.sqrt (z.H.clock (n + 1)) : ℂ), fun i => diag_size ht (p2 i), a1⟩,
    ⟨fun x => -d₂ x / (Real.sqrt (z.H.clock (n + 1)) : ℂ), fun i => diag_size ht (q2 i), a2⟩⟩

end

end Anderson3D.MomRun
