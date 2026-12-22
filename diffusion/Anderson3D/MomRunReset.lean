import Anderson3D.AugRunResetRun

/-!
# The two exact resets of one stage change the operator by a small diagonal

For one stage of the finished run at one energy (`StageView`):

* `HalfView.site_shift`: at a site which is active after the stage, commit and second reset keep the label, the report `a`
  and the length `ℓ`, and change `rExact` by at most `budget3`.
* `HalfView.quiet`: if nothing is pending after the first reset, the commit removes nothing, nothing is pending after the
  stage, and the operator changes by a diagonal matrix with entries at most `t · budget3`, zero off the active sites.
* `StageView.second_reset`: the same with the resolvent identity.
* `StageView.first_reset_diag`: the corresponding statement for the first reset, from `root_small`.
* `budget3_eq`, `budget3_le_rate`: the size, `C t^(a*/2) log (2/t)`, and `C' t^(a*/4)`.
-/

namespace Anderson3D.MomRun

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.StageTrans
open Anderson3D.GapBIn (cOut)
open Anderson3D.SweepReset Anderson3D.GapCLegal Anderson3D.OrdinaryTile Anderson3D.GapCRow
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry Anderson3D.AugSweep
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc
open AndersonTools

noncomputable section

section Diag

variable {L : ℕ} [NeZero L]

/-- Two states with the same labels, reports, clock and energy differ by the diagonal `-t (r' - r)` on the active
sites. -/
lemma fullOp_shift {st st' : GlobalStageState L} (ht : st'.t = st.t) (hE : st'.E = st.E)
    (hk : ∀ x, (st'.site x).kind = (st.site x).kind) (ha : ∀ x, (st'.site x).a = (st.site x).a) :
    st'.fullOp = st.fullOp + Matrix.diagonal (fun x => if x ∈ st.activeSet then
      -((st.t : ℂ) * ((st'.site x).rExact - (st.site x).rExact)) else 0) := by
  have hd : st'.physDiag = fun x => st.physDiag x + (if x ∈ st.activeSet then
      -((st.t : ℂ) * ((st'.site x).rExact - (st.site x).rExact)) else 0) := by
    funext x
    unfold GlobalStageState.physDiag
    rw [hk x, ha x, ht]
    by_cases hx : x ∈ st.activeSet
    · have h : (st.site x).kind ≠ .terminal := (Finset.mem_filter.1 hx).2
      rw [ite_eq_left hx]
      cases hkx : (st.site x).kind with
      | terminal => exact absurd hkx h
      | coupled => simp only; ring
      | auxiliary => simp only; ring
    · have h : (st.site x).kind = .terminal := by
        by_contra h; exact hx (by simp [GlobalStageState.activeSet, h])
      rw [ite_eq_right hx, h, add_zero]
  unfold GlobalStageState.fullOp
  rw [hd, hE, ← Matrix.diagonal_add]
  abel

/-- Resolvent identity. -/
lemma fullRes_shift {st st' : GlobalStageState L} {D : Matrix (Torus3D L) (Torus3D L) ℂ}
    (h : st'.fullOp = st.fullOp + D) (h0 : st.fullRes * st.fullOp = 1) (h1 : st'.fullOp * st'.fullRes = 1) :
    st'.fullRes - st.fullRes = -(st.fullRes * D * st'.fullRes) := by
  have hD : D = st'.fullOp - st.fullOp := by rw [h]; abel
  rw [hD, Matrix.mul_sub, Matrix.sub_mul, h0, Matrix.mul_assoc, h1, Matrix.mul_one, Matrix.one_mul]
  abel

/-- No components, no installation. -/
lemma rule_empty {st : GlobalStageState L} {V F : Finset (Torus3D L)} {leaf : Torus3D L → Prop}
    (R : GapC.ClearingRule st V F leaf) (hp : st.pendingSet = ∅) : V = ∅ ∧ F = ∅ := by
  have he : ∀ r, eligibleSmallComponents st r = ∅ := fun r => by
    simp [eligibleSmallComponents, pendComponents, hp]
  constructor
  · refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
    obtain ⟨B, hB, -⟩ := (R.install v).1 hv
    have := R.succ_sub hB
    rw [he] at this
    exact absurd this (Finset.notMem_empty _)
  · refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    rcases R.fail_near x hx with h | ⟨B, hB, -⟩
    · rw [hp] at h; exact absurd h (Finset.notMem_empty _)
    · rw [he] at hB; exact absurd hB (Finset.notMem_empty _)

end Diag

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}
  {z : Hz k} {T : StoredData z.I}

/-- The size of the correction of a reset, written out. -/
lemma budget3_eq (z : Hz k) (n : ℕ) : budget3 z.H exp3 k.Cθ n =
    k.Cθ * (z.H.clock (n + 1) ^ (Freedman.aStarPar / 2) * Real.log (2 / z.H.clock (n + 1))) := rfl

/-- The same as a power of the clock; `logK k` depends on the constants `k` only. -/
lemma budget3_le_rate (z : Hz k) (n : ℕ) :
    budget3 z.H exp3 k.Cθ n ≤ logK k * z.H.clock n ^ (Freedman.aStarPar / 4) := by
  have h := logBudget z.H k.hCθ.le exp3_pos n (z.H.clock_pos (n + 1)) (clock_succ_le z.H n)
  have e : Freedman.aStarPar / 4 = exp3 / 2 := by unfold exp3; ring
  rw [e]
  exact h

/-- **Commit and second reset at a surviving site.** -/
theorem HalfView.site_shift {ω : z.Om} {n : ℕ} {mid N : GlobalStageState z.H.L} (V : HalfView z ω n mid N)
    {i : Torus3D z.H.L} (hi : i ∈ N.activeSet) :
    i ∈ mid.activeSet ∧ (N.site i).kind = (mid.site i).kind ∧ (N.site i).a = (mid.site i).a ∧
      (N.site i).ℓ = (mid.site i).ℓ ∧
      ‖(N.site i).rExact - (mid.site i).rExact‖ ≤ budget3 z.H exp3 k.Cθ n := by
  cases V with
  | noclear =>
    refine ⟨hi, rfl, rfl, rfl, ?_⟩
    rw [sub_self, norm_zero]; exact budget3_nonneg z n
  | clear V F hcl R hTT zz rs hz =>
    have hi' : i ∈ (applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F).activeSet := hi
    have hV : i ∉ V := by
      rw [applySimultaneousCommit_activeSet] at hi'
      exact (Finset.mem_sdiff.1 hi').2
    have hm : i ∈ mid.activeSet := CommitRows.surv_sub (P := z.P) (H := z.H) hi'
    have e : ∀ {β : Type} (f : SiteData → β), (∀ d : SiteData, f { d with pending := true } = f d) →
        f ((applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) V F).site i) = f (mid.site i) := by
      intro β f hf
      change f (if i ∈ V then _ else if i ∈ F then _ else _) = _
      rw [ite_eq_right hV]
      by_cases hF : i ∈ F
      · rw [ite_eq_left hF]; exact hf _
      · rw [ite_eq_right hF]
    refine ⟨hm, e SiteData.kind fun _ => rfl, e SiteData.a fun _ => rfl, e SiteData.ℓ fun _ => rfl, ?_⟩
    rw [updateActiveR_rExact _ _ _ i hi', e SiteData.rExact fun _ => rfl, add_sub_cancel_left]
    exact (norm_le_pi_norm zz _).trans hz

/-- **Nothing pending: the second half of the stage is one diagonal change.** -/
theorem HalfView.quiet {ω : z.Om} {n : ℕ} {mid N : GlobalStageState z.H.L} (V : HalfView z ω n mid N)
    (ht : 0 ≤ mid.t) (hp : mid.pendingSet = ∅) :
    N.activeSet = mid.activeSet ∧ N.pendingSet = ∅ ∧ N.t = mid.t ∧ N.E = mid.E ∧
      (∀ i, (N.site i).kind = (mid.site i).kind ∧ (N.site i).a = (mid.site i).a) ∧
      ∃ d : Torus3D z.H.L → ℂ, (∀ i ∉ mid.activeSet, d i = 0) ∧
        (∀ i, ‖d i‖ ≤ mid.t * budget3 z.H exp3 k.Cθ n) ∧ N.fullOp = mid.fullOp + Matrix.diagonal d := by
  have hB := budget3_nonneg z n
  have hsh := @HalfView.site_shift _ _ _ _ _ k z ω n mid N V
  have main : N.activeSet = mid.activeSet → N.pendingSet = ∅ → N.t = mid.t → N.E = mid.E →
      (∀ i, (N.site i).kind = (mid.site i).kind ∧ (N.site i).a = (mid.site i).a) →
      N.activeSet = mid.activeSet ∧ N.pendingSet = ∅ ∧ N.t = mid.t ∧ N.E = mid.E ∧
      (∀ i, (N.site i).kind = (mid.site i).kind ∧ (N.site i).a = (mid.site i).a) ∧
      ∃ d : Torus3D z.H.L → ℂ, (∀ i ∉ mid.activeSet, d i = 0) ∧
        (∀ i, ‖d i‖ ≤ mid.t * budget3 z.H exp3 k.Cθ n) ∧ N.fullOp = mid.fullOp + Matrix.diagonal d :=
    fun e1 e2 e3 e4 e5 => ⟨e1, e2, e3, e4, e5, _, fun i hi => ite_eq_right hi, fun i => by
      by_cases hi : i ∈ mid.activeSet
      · rw [ite_eq_left hi, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
        exact mul_le_mul_of_nonneg_left (hsh (e1 ▸ hi)).2.2.2.2 ht
      · rw [ite_eq_right hi, norm_zero]; positivity, fullOp_shift e3 e4 (fun i => (e5 i).1) fun i => (e5 i).2⟩
  cases V with
  | noclear => exact main rfl hp rfl rfl fun _ => ⟨rfl, rfl⟩
  | clear V F hcl R hTT zz rs hz =>
    obtain ⟨rfl, rfl⟩ := rule_empty R.rule hp
    refine main ?_ ?_ rfl rfl fun i => ⟨?_, ?_⟩
    · change (applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) ∅ ∅).activeSet = _
      rw [applySimultaneousCommit_activeSet, Finset.sdiff_empty]
    · change (applySimultaneousCommit mid z.P.σ (fullOmegaTrueSign ω) ∅ ∅).pendingSet = _
      rw [GapC.applySimultaneousCommit_pendingSet, hp]; simp
    · simp [updateActiveR, applySimultaneousCommit]
    · simp [updateActiveR, applySimultaneousCommit]

/-- The same with the resolvent identity, between two legal states. -/
theorem HalfView.quiet_res {ω : z.Om} {n : ℕ} {mid N : GlobalStageState z.H.L} (V : HalfView z ω n mid N)
    (hleg : LegalStageBoundary z.P z.H (fullOmegaTrueSign ω) mid) (ht : mid.t = z.H.clock (n + 1))
    (hN : LegalStageBoundary z.P z.H (fullOmegaTrueSign ω) N) (hp : mid.pendingSet = ∅) :
    N.activeSet = mid.activeSet ∧ N.pendingSet = ∅ ∧
      ∃ d : Torus3D z.H.L → ℂ, (∀ i ∉ mid.activeSet, d i = 0) ∧
        (∀ i, ‖d i‖ ≤ z.H.clock (n + 1) * budget3 z.H exp3 k.Cθ n) ∧
        N.fullOp = mid.fullOp + Matrix.diagonal d ∧
        N.fullRes - mid.fullRes = -(mid.fullRes * Matrix.diagonal d * N.fullRes) := by
  obtain ⟨e1, e2, -, -, -, d, d1, d2, d3⟩ := HalfView.quiet V (by rw [ht]; exact (z.H.clock_pos _).le) hp
  rw [ht] at d2
  exact ⟨e1, e2, d, d1, d2, d3, fullRes_shift d3 hleg.inv_left hN.inv_right⟩

/-- The first reset of an abstract stored run: a diagonal change of the operator. -/
lemma next_diag {P : ScaleParams} {H : HorizonConfig P} {X : Type} {W : X → Type} {D : ExecDataM P H X W}
    {ω : FullOmega H.L H.m X W} {s : Fin H.m} {st : ℝ → GlobalStageState H.L} {E e₀ : ℝ}
    (hTT : IsUnit (termBlockReal (execSweepStateM D ω s st E)).det)
    (hleg : LegalStageBoundary P H (fullOmegaTrueSign ω) (execNextM D ω s st E))
    (h0 : 0 ≤ e₀) (hz : ∀ i, ‖execZM D ω s st E i‖ ≤ e₀) (hε : e₀ ≤ P.c_r / 2) :
    ∃ d : Torus3D H.L → ℂ, (∀ i ∉ (execSweepStateM D ω s st E).activeSet, d i = 0) ∧
      (∀ i, ‖d i‖ ≤ H.clock (s.val + 1) * e₀) ∧
      (execNextM D ω s st E).fullOp = (execSweepStateM D ω s st E).fullOp + Matrix.diagonal d ∧
      (execNextM D ω s st E).fullRes - (execSweepStateM D ω s st E).fullRes =
        -((execSweepStateM D ω s st E).fullRes * Matrix.diagonal d * (execNextM D ω s st E).fullRes) := by
  have hset : (execSweepStateM D ω s st E).t = H.clock (s.val + 1) := rfl
  have hmid : execNextM D ω s st E = updateActiveR (execSweepStateM D ω s st E)
    (fun i => ((execSweepStateM D ω s st E).site i.1).rExact + execZM D ω s st E i)
    (fun i => D.stored ω s st E i.1) := rfl
  rw [hmid] at hleg ⊢
  generalize execZM D ω s st E = zz at *
  generalize (fun i : {i // i ∈ (execSweepStateM D ω s st E).activeSet} => D.stored ω s st E i.1) = rs at *
  clear hmid
  generalize execSweepStateM D ω s st E = se at *
  have hr : ∀ i (hi : i ∈ se.activeSet), ((updateActiveR se (fun i => (se.site i.1).rExact + zz i) rs).site i).rExact =
      (se.site i).rExact + zz ⟨i, hi⟩ := fun i hi => updateActiveR_rExact se _ _ i hi
  have hop := fullOp_shift (st := se) (st' := updateActiveR se (fun i => (se.site i.1).rExact + zz i) rs)
    rfl rfl (fun _ => rfl) fun _ => rfl
  have hcl := H.clock_pos (s.val + 1)
  have him : ∀ i : {i // i ∈ se.activeSet}, 0 < ((se.site i.1).rExact).im := fun i => by
    have g1 := (hleg.r_bounds i.1 i.2).1
    rw [hr i.1 i.2, Complex.add_im] at g1
    have g2 := (Complex.abs_im_le_norm (zz i)).trans ((hz i).trans hε)
    have g3 := P.hcr_pos
    have g4 := (abs_le.1 g2).2
    change P.c_r ≤ _ + (zz i).im at g1
    linarith
  have hinv : se.fullRes * se.fullOp = 1 := by
    have h := (updateActiveR_schur_bridge (by have := H.hL_ge8; omega) se (hset ▸ hcl)
      (fun i hi => P.hcell_pos.trans_le (hleg.ell_bounds i hi).1) hTT
      (fun i => (se.site i.1).rExact) (fun i => (se.site i.1).rStored) him).2.1
    have e : (updateActiveR se (fun i => (se.site i.1).rExact) fun i => (se.site i.1).rStored).fullOp =
        se.fullOp := by
      rw [fullOp_shift (st := se) (st' := updateActiveR se (fun i => (se.site i.1).rExact)
        fun i => (se.site i.1).rStored) rfl rfl (fun _ => rfl) fun _ => rfl]
      have : (fun x => if x ∈ se.activeSet then -((se.t : ℂ) * (((updateActiveR se
          (fun i => (se.site i.1).rExact) fun i => (se.site i.1).rStored).site x).rExact -
            (se.site x).rExact)) else 0) = fun _ => 0 := by
        funext x
        by_cases hx : x ∈ se.activeSet
        · rw [ite_eq_left hx, updateActiveR_rExact _ _ _ x hx, sub_self, mul_zero, neg_zero]
        · rw [ite_eq_right hx]
      rw [this, Matrix.diagonal_zero, add_zero]
    unfold GlobalStageState.fullRes at h ⊢
    rwa [e] at h
  refine ⟨_, fun i hi => ite_eq_right hi, fun i => ?_, hop, fullRes_shift hop hinv hleg.inv_right⟩
  by_cases hi : i ∈ se.activeSet
  · rw [ite_eq_left hi, hr i hi, add_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hset ▸ hcl.le), hset]
    exact mul_le_mul_of_nonneg_left (hz ⟨i, hi⟩) hcl.le
  · rw [ite_eq_right hi, norm_zero]
    exact mul_nonneg hcl.le h0

section Stage

variable {ω : z.Om} {n : ℕ} {hn : n + 1 ≤ z.H.m} {st : ℝ → GlobalStageState z.H.L} {cuts : Finset ℝ} {E : ℝ}
  {N : GlobalStageState z.H.L}

/-- **The second reset of a stage with nothing pending**: a diagonal change of the operator, with entries at most
`t_{n+1} · budget3`, and the resolvent identity. -/
theorem StageView.second_reset (V : StageView z T ω n hn st cuts E N) (L : LocalRow z T) (h1 : SoundRow z T)
    (h2 : RetryRow z T) (h3 : FirstNearRow z T) (h4 : JoinRow z T) (hE : E ∈ Ioo z.P.u z.P.v)
    (hp : (execNextM (Ex3 z T) ω ⟨n, hn⟩ st E).pendingSet = ∅) :
    N.activeSet = (execNextM (Ex3 z T) ω ⟨n, hn⟩ st E).activeSet ∧ N.pendingSet = ∅ ∧
      ∃ d : Torus3D z.H.L → ℂ, (∀ i ∉ (execNextM (Ex3 z T) ω ⟨n, hn⟩ st E).activeSet, d i = 0) ∧
        (∀ i, ‖d i‖ ≤ z.H.clock (n + 1) * budget3 z.H exp3 k.Cθ n) ∧
        N.fullOp = (execNextM (Ex3 z T) ω ⟨n, hn⟩ st E).fullOp + Matrix.diagonal d ∧
        N.fullRes - (execNextM (Ex3 z T) ω ⟨n, hn⟩ st E).fullRes =
          -((execNextM (Ex3 z T) ω ⟨n, hn⟩ st E).fullRes * Matrix.diagonal d * N.fullRes) := by
  obtain ⟨hleg, ht⟩ := V.mid_legal L h1 h2 h3 h4 hE
  have q := HalfView.quiet_res V.half hleg ht V.legal hp
  with_reducible exact q

/-- **The first reset**, in the same form. -/
theorem StageView.first_reset_diag (V : StageView z T ω n hn st cuts E N) (L : LocalRow z T) (h1 : SoundRow z T)
    (h2 : RetryRow z T) (h3 : FirstNearRow z T) (h4 : JoinRow z T) (hE : E ∈ Ioo z.P.u z.P.v) :
    ∃ d : Torus3D z.H.L → ℂ, (∀ i ∉ (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E).activeSet, d i = 0) ∧
      (∀ i, ‖d i‖ ≤ z.H.clock (n + 1) * (budget3 z.H exp3 k.Cθ n + precBd z.H n)) ∧
      (execNextM (Ex3 z T) ω ⟨n, hn⟩ st E).fullOp =
        (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E).fullOp + Matrix.diagonal d ∧
      (execNextM (Ex3 z T) ω ⟨n, hn⟩ st E).fullRes - (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E).fullRes =
        -((execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E).fullRes * Matrix.diagonal d *
          (execNextM (Ex3 z T) ω ⟨n, hn⟩ st E).fullRes) := by
  obtain ⟨hleg, -⟩ := V.mid_legal L h1 h2 h3 h4 hE
  have hin := V.buf
  have hnp := mem_execCuts_of_prev V.off
  have hD : RunLocOK (RL3 z T) z.P.u z.P.v := schedRunLocOK _ _ _ _ L.ok z.S0
  have hTT := termBlock_storedExec (rad := (stdRad z.H k.Kr ·.val)) hD hin.2.rest.1 hE
    (hin.1.2.energy E hE hnp) V.off
  have hz0 : 0 ≤ budget3 z.H exp3 k.Cθ n + precBd z.H n :=
    add_nonneg (budget3_nonneg z n) (precBd_nonneg z.H n)
  exact next_diag (P := z.P) (H := z.H) hTT hleg hz0
    (fun x => root_small (s := ⟨n, hn⟩) L h1 h2 h3 h4 hin hE V.off x) (budget_small z n)

end Stage

end

end Anderson3D.MomRun
