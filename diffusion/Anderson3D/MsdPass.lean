import Anderson3D.MsdPassAbs
import Anderson3D.MsdLocQuiet
import Anderson3D.MsdLocAcc
import Anderson3D.AugRunResetRun
import Anderson3D.AugSweepNode

/-!
# From the end of a sweep to the start of the next one

Moment proof, step 13 and both resets of step 14, for the finished run at one energy and one sample.

* `end_kernel`: at the end of the sweep all masses are `q`, so the kernel and the diagonal are those of the state at the next clock.
* `exec_end_kernel`: the same for a stored run.
* `next_inv`: the state at the end of the sweep is invertible, with the lower bound `c_r / 2`.
* `pass_states`: `pass_abs` for three states.
* **`pass_step`**: the weighted potential at the start of the sweep of stage `n + 1` is at most `q` times the one at the end of the sweep of
  stage `n`, up to a relative error `K C₁^14 η^-2 t^rateExp`, where `K` depends on the constants `k` only.
-/

namespace Anderson3D.MomRun

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.Buf0 Anderson3D.Multiscale Anderson3D.GapC Anderson3D.SweepReset
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry Anderson3D.AugSweep Anderson3D.Msd
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue Anderson3D.GapALegal
open Anderson3D.GapAReset2 Anderson3D.StageTrans Anderson3D.OrdinaryTile
open AndersonTools
open AndersonTools.Traces (OpNormLe)

noncomputable section

/-! ### The end of the sweep -/

/-- **The end of the sweep.** -/
lemma end_kernel {P : ScaleParams} {H : HorizonConfig P} {s : ℕ} {Ω : Type} {sch : SweepSchedule P H Ω s} {ω : Ω}
    {d : ∀ k, TileDecision sch k} {st0 : GlobalStageState H.L}
    (hq : ∀ i ∈ (sweepRunM sch ω d st0).st.activeSet, (sweepRunM sch ω d st0).mass i = P.q) (av : Torus3D H.L → ℝ) (β : ℝ) :
    let acc := prefixAccM sch ω d st0 sch.order.length
    sqM (rawG (sweepEndM sch ω d st0)) = P.q • accK (H.clock s) acc.st acc.mass ∧
      (fun i => P.q⁻¹ * accB av β acc.st acc.mass i) =
        fun i => if i ∈ (sweepEndM sch ω d st0).activeSet then av i ^ 2 * (1 - β / P.q) else 0 := by
  intro acc
  have hm : MassState.Matches (accM sch acc) (sweepEndM sch ω d st0) := matches_end hq
  have ha : (sweepEndM sch ω d st0).activeSet = acc.st.activeSet := by rw [← hm.act_eq]; exact ofAcc_act _ _ _
  have hr := hm.res_eq
  have hmq : ∀ i ∈ acc.st.activeSet, acc.mass i = P.q := by
    have e : acc = sweepRunM sch ω d st0 := prefixAccM_length sch ω d st0
    rw [e]; exact hq
  have hq0 : 0 < P.q := by have := P.hq_lo; linarith
  have hst : (sweepEndM sch ω d st0).t = P.q * H.clock s := H.clock_succ s
  have h0 := H.clock_pos s
  constructor
  · rw [sqM_rawG (by rw [hst]; positivity)]
    ext i j
    have e1 : accK (H.clock s) acc.st acc.mass i j =
        ‖(if i ∈ acc.st.activeSet ∧ j ∈ acc.st.activeSet then (Real.sqrt (H.clock s) : ℂ) * (sweepEndM sch ω d st0).fullRes i j else 0 : ℂ)‖ ^ 2 := by
      rw [← hr, ← ofAcc_act (H.clock s) acc.st acc.mass]; rfl
    rw [Matrix.smul_apply, smul_eq_mul, e1]
    unfold kerSt
    rw [ha, hst]
    split_ifs
    · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h0.le]; ring
    · simp
  · funext i
    rw [ha]
    unfold accB
    split_ifs with hi
    · rw [hmq i hi]; field_simp
    · rw [mul_zero]

/-- The same for the sweep of a stored run. -/
lemma exec_end_kernel {P : ScaleParams} {H : HorizonConfig P} {X : Type} {W : X → Type} {D : ExecDataM P H X W}
    {ω : FullOmega H.L H.m X W} {s : Fin H.m} {st : ℝ → GlobalStageState H.L} {E : ℝ}
    (hq : ∀ i ∈ (sweepRunM (D.sched s) ω (D.dec ω s st E) (st E)).st.activeSet,
      (sweepRunM (D.sched s) ω (D.dec ω s st E) (st E)).mass i = P.q) (av : Torus3D H.L → ℝ) (β : ℝ)
    {acc : SweepAccM H.L (D.sched s).nT} (hacc : acc = prefixAccM (D.sched s) ω (D.dec ω s st E) (st E) (D.sched s).order.length)
    {τ : ℝ} (hτ : H.clock s.val = τ) :
    sqM (rawG (execSweepStateM D ω s st E)) = P.q • accK τ acc.st acc.mass ∧
      (fun i => P.q⁻¹ * accB av β acc.st acc.mass i) =
        fun i => if i ∈ (execSweepStateM D ω s st E).activeSet then av i ^ 2 * (1 - β / P.q) else 0 := by
  subst hacc hτ; exact end_kernel hq av β

/-- The state before the first reset is invertible, and its damping is at least `c_r / 2`. -/
lemma next_inv {P : ScaleParams} {H : HorizonConfig P} {X : Type} {W : X → Type} {D : ExecDataM P H X W}
    {ω : FullOmega H.L H.m X W} {s : Fin H.m} {st : ℝ → GlobalStageState H.L} {E e₀ : ℝ}
    (hTT : IsUnit (termBlockReal (execSweepStateM D ω s st E)).det)
    (hleg : LegalStageBoundary P H (fullOmegaTrueSign ω) (execNextM D ω s st E))
    (hz : ∀ i, ‖execZM D ω s st E i‖ ≤ e₀) (hε : e₀ ≤ P.c_r / 2) :
    (∀ i ∈ (execSweepStateM D ω s st E).activeSet, P.c_r / 2 ≤ ((execSweepStateM D ω s st E).site i).rExact.im) ∧
      (execSweepStateM D ω s st E).fullOp * (execSweepStateM D ω s st E).fullRes = 1 := by
  have hset : (execSweepStateM D ω s st E).t = H.clock (s.val + 1) := rfl
  have hmid : execNextM D ω s st E = updateActiveR (execSweepStateM D ω s st E)
    (fun i => ((execSweepStateM D ω s st E).site i.1).rExact + execZM D ω s st E i)
    (fun i => D.stored ω s st E i.1) := rfl
  rw [hmid] at hleg
  generalize execZM D ω s st E = zz at *
  generalize (fun i : {i // i ∈ (execSweepStateM D ω s st E).activeSet} => D.stored ω s st E i.1) = rs at *
  clear hmid
  generalize execSweepStateM D ω s st E = se at *
  have hr : ∀ i (hi : i ∈ se.activeSet), ((updateActiveR se (fun i => (se.site i.1).rExact + zz i) rs).site i).rExact =
      (se.site i).rExact + zz ⟨i, hi⟩ := fun i hi => updateActiveR_rExact se _ _ i hi
  have hcl := H.clock_pos (s.val + 1)
  have him2 : ∀ i ∈ se.activeSet, P.c_r / 2 ≤ ((se.site i).rExact).im := fun i hi => by
    have g1 := (hleg.r_bounds i hi).1
    rw [hr i hi, Complex.add_im] at g1
    have g2 := (Complex.abs_im_le_norm (zz ⟨i, hi⟩)).trans ((hz ⟨i, hi⟩).trans hε)
    have g4 := (abs_le.1 g2).2
    linarith
  refine ⟨him2, mul_eq_one_comm.1 ?_⟩
  have him : ∀ i : {i // i ∈ se.activeSet}, 0 < ((se.site i.1).rExact).im := fun i =>
    (half_pos P.hcr_pos).trans_le (him2 i.1 i.2)
  have h := (updateActiveR_schur_bridge (by have := H.hL_ge8; omega) se (hset ▸ hcl)
    (fun i hi => P.hcell_pos.trans_le (hleg.ell_bounds i hi).1) hTT
    (fun i => (se.site i.1).rExact) (fun i => (se.site i.1).rStored) him).2.1
  have e : (updateActiveR se (fun i => (se.site i.1).rExact) fun i => (se.site i.1).rStored).fullOp = se.fullOp := by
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

/-- Half of the lower bound of the damping of a legal state. -/
lemma legal_half {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}
    (h : LegalStageBoundary P H η st) : ∀ i ∈ st.activeSet, P.c_r / 2 ≤ (st.site i).rExact.im := fun i hi =>
  (half_le_self P.hcr_pos.le).trans (h.r_bounds i hi).1

/-! ### Three states -/

/-- **`pass_abs` for the states before, between and after the two resets.** -/
theorem pass_states {L : ℕ} [NeZero L] (hL : 3 ≤ L) {se md N : GlobalStageState L} {M : Matrix (Torus3D L) (Torus3D L) ℝ}
    {B av av' : Torus3D L → ℝ} {q β cr t e₀ δ₀ A K C D η : ℝ} (hq0 : 0 < q) (hβ0 : 0 ≤ β) (hβq : β ≤ q)
    (hM : sqM (rawG se) = q • M) (hB : (fun i => q⁻¹ * B i) = fun i => if i ∈ se.activeSet then av i ^ 2 * (1 - β / q) else 0)
    (ht : 0 < t) (t1 : se.t = t) (t2 : md.t = t) (t3 : N.t = t) (hcr : 0 < cr)
    (r1 : ∀ i ∈ se.activeSet, cr ≤ (se.site i).rExact.im) (r2 : ∀ i ∈ md.activeSet, cr ≤ (md.site i).rExact.im)
    (r3 : ∀ i ∈ N.activeSet, cr ≤ (N.site i).rExact.im) (i1 : se.fullOp * se.fullRes = 1) (i2 : md.fullOp * md.fullRes = 1)
    (i3 : N.fullOp * N.fullRes = 1) (hAN : N.activeSet = se.activeSet) (he₀ : 0 < e₀) {y y' : Torus3D L → ℂ}
    (hy : ∀ i, ‖y i‖ ≤ Real.sqrt t * e₀) (hy' : ∀ i, ‖y' i‖ ≤ Real.sqrt t * e₀)
    (hF : ∀ i j, rawG md i j = rawG se i j + mid (rawG se) (rawG md) y i j)
    (hF' : ∀ i j, rawG N i j = rawG md i j + mid (rawG md) (rawG N) y' i j)
    (hrow : ∀ i ∈ se.activeSet, t * ∑ j ∈ se.activeSet, ‖se.fullRes i j‖ ^ 2 ≤ K)
    (a0 : ∀ i, 0 ≤ av i) (a0' : ∀ i, 0 ≤ av' i) (a1 : ∀ i ∈ se.activeSet, av i ≤ A) (a1' : ∀ i ∈ se.activeSet, av' i ≤ A)
    (hA0 : 0 ≤ A) (hδ : ∀ i ∈ se.activeSet, |av' i - av i| ≤ δ₀) (hδ0 : 0 ≤ δ₀) (hAK : A ^ 2 ≤ K) (hK : 1 ≤ K)
    {ι : Type*} [Fintype ι] {Q : CutSys (Torus3D L) ι} {ρ : Torus3D L → Torus3D L → ℝ} (hQ : Q.Ok ρ C) (hρ : Cuts ρ C)
    (hl : ∀ i j, ρ i j ≤ C * Q.tot i j) (hw : WOk ρ D C) (hD : (Fintype.card (Torus3D L) : ℝ) ≤ D) (hη1 : η ≤ 1) {v v' : Torus3D L → ℝ}
    (hc : Con (M * Matrix.diagonal B) v η)
    (hc' : Con (kerSt N * Matrix.diagonal fun i => if i ∈ N.activeSet then av' i ^ 2 * (1 - β / q) else 0) v' η)
    (hv : ∀ i, C⁻¹ ≤ v i ∧ v i ≤ C) (hv' : ∀ i, C⁻¹ ≤ v' i ∧ v' i ≤ C)
    (hsm : 26112 * C ^ 12 * K ^ 5 * (η⁻¹) ^ 2 * (cr⁻¹ * e₀ + 2 * A * δ₀) ≤ 1) :
    wsum Q.tot (pot (kerSt N) fun i => if i ∈ N.activeSet then av' i ^ 2 * (1 - β / q) else 0) ≤ q * wsum Q.tot (pot M B) +
      52224 * C ^ 14 * K ^ 5 * (η⁻¹) ^ 2 * (cr⁻¹ * e₀ + 2 * A * δ₀) * (q * wsum Q.tot (pot M B) + D) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hf0 : 0 ≤ 1 - β / q := sub_nonneg.2 ((div_le_one hq0).2 hβq)
  have hf1 : 1 - β / q ≤ 1 := sub_le_self _ (div_nonneg hβ0 hq0.le)
  set b : Torus3D L → ℝ := fun i => q⁻¹ * B i with hb
  set b' : Torus3D L → ℝ := fun i => if i ∈ N.activeSet then av' i ^ 2 * (1 - β / q) else 0 with hb'
  have eb : ∀ i, b i = if i ∈ se.activeSet then av i ^ 2 * (1 - β / q) else 0 := fun i => congrFun hB i
  have eb' : ∀ i, b' i = if i ∈ se.activeSet then av' i ^ 2 * (1 - β / q) else 0 := fun i => by rw [hb', hAN]
  have eN : sqM (rawG N) = kerSt N := sqM_rawG (by rw [t3]; exact ht.le)
  have eS : sqM (rawG se) = kerSt se := sqM_rawG (by rw [t1]; exact ht.le)
  have eM : sqM (rawG se) * Matrix.diagonal b = M * Matrix.diagonal B := by
    rw [hM]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, hb]
    field_simp
  have eP : wsum Q.tot (pot (sqM (rawG se)) b) = q * wsum Q.tot (pot M B) := by
    rw [hM, hb, pot_scale hq0.ne']
    unfold wsum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_apply, smul_eq_mul]; ring
  have o1 := rawG_op hL (st := se) (by rw [t1]; exact ht) hcr r1 i1
  have o2 := rawG_op hL (st := md) (by rw [t2]; exact ht) hcr r2 i2
  have o3 := rawG_op hL (st := N) (by rw [t3]; exact ht) hcr r3 i3
  rw [t1] at o1; rw [t2] at o2; rw [t3] at o3
  have bd : ∀ {u : Torus3D L → ℝ}, (∀ i, 0 ≤ u i) → (∀ i ∈ se.activeSet, u i ≤ A) → ∀ i,
      0 ≤ (if i ∈ se.activeSet then u i ^ 2 * (1 - β / q) else 0) ∧ (if i ∈ se.activeSet then u i ^ 2 * (1 - β / q) else 0) ≤ K :=
    fun {u} u0 u1 i => by
      split_ifs with hi
      · refine ⟨mul_nonneg (sq_nonneg _) hf0, ?_⟩
        calc _ ≤ A ^ 2 * 1 := mul_le_mul (pow_le_pow_left₀ (u0 i) (u1 i hi) 2) hf1 hf0 (sq_nonneg _)
          _ ≤ K := by rw [mul_one]; exact hAK
      · exact ⟨le_rfl, by linarith⟩
  have hbδ : ∀ i, |b' i - b i| ≤ 2 * A * δ₀ := fun i => by
    rw [eb, eb']
    split_ifs with hi
    · have e : av' i ^ 2 * (1 - β / q) - av i ^ 2 * (1 - β / q) = (av' i - av i) * ((av' i + av i) * (1 - β / q)) := by ring
      rw [e, abs_mul]
      have g0 : 0 ≤ (av' i + av i) * (1 - β / q) := mul_nonneg (add_nonneg (a0' i) (a0 i)) hf0
      rw [abs_of_nonneg g0]
      have g1 : (av' i + av i) * (1 - β / q) ≤ 2 * A * 1 :=
        mul_le_mul (by linarith [a1 i hi, a1' i hi]) hf1 hf0 (by linarith)
      exact (mul_le_mul (hδ i hi) g1 g0 hδ0).trans (le_of_eq (by ring))
    · rw [sub_zero, abs_zero]; positivity
  have hrow' : ∀ i, ∑ j, sqM (rawG se) i j ≤ K := fun i => by
    rw [eS]
    unfold kerSt
    by_cases hi : i ∈ se.activeSet
    · refine le_trans (le_of_eq ?_) (hrow i hi)
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ se.activeSet)]
      · exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left ⟨hi, hj⟩, t1]
      · intro j _ hj; exact ite_eq_right fun h => hj h.2
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hi h.1)) (by linarith)
  have hcS : Con (sqM (rawG se) * Matrix.diagonal b) v η := by rw [eM]; exact hc
  have hcN : Con (sqM (rawG N) * Matrix.diagonal b') v' η := by rw [eN]; exact hc'
  have hNe : (cr * Real.sqrt t)⁻¹ * (Real.sqrt t * e₀) ≤ cr⁻¹ * e₀ := le_of_eq (by field_simp)
  have key := pass_abs (Q := Q) (h₁ := rawG se) (h₂ := rawG md) (h₃ := rawG N) (b := b) (b' := b') hQ hρ hl hw hD
    (rawG_symm hL se) (rawG_symm hL md) (rawG_symm hL N) o1 o2 o3 (by positivity) hy hy' hF hF' hK hrow'
    (fun i => by rw [eb]; exact (bd a0 a1 i).1) (fun i => by rw [eb]; exact (bd a0 a1 i).2)
    (fun i => by rw [eb']; exact (bd a0' a1' i).1) (fun i => by rw [eb']; exact (bd a0' a1' i).2)
    hbδ (by positivity) hη1 hcS hcN hv hv' hNe (by positivity) hsm
  rw [eP, eN] at key
  exact key

/-! ### The run -/

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb} {z : Hz k} {T : StoredData z.I}

/-- The state before the first reset of the run is invertible. -/
lemma run_end_inv {ω : z.Om} {n : ℕ} {hn : n + 1 ≤ z.H.m} {st : ℝ → GlobalStageState z.H.L} {cuts : Finset ℝ} {E : ℝ}
    {N : GlobalStageState z.H.L} (V : StageView z T ω n hn st cuts E N) (L : LocalRow z T) (h1 : SoundRow z T)
    (h2 : RetryRow z T) (h3 : FirstNearRow z T) (h4 : JoinRow z T) (hE : E ∈ Ioo z.P.u z.P.v) :
    (∀ i ∈ (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E).activeSet,
        z.P.c_r / 2 ≤ ((execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E).site i).rExact.im) ∧
      (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E).fullOp * (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E).fullRes = 1 := by
  obtain ⟨hleg, -⟩ := V.mid_legal L h1 h2 h3 h4 hE
  have hin := V.buf
  have hnp := mem_execCuts_of_prev V.off
  have hD : RunLocOK (RL3 z T) z.P.u z.P.v := schedRunLocOK _ _ _ _ L.ok z.S0
  have hTT := termBlock_storedExec (rad := (stdRad z.H k.Kr ·.val)) hD hin.2.rest.1 hE
    (hin.1.2.energy E hE hnp) V.off
  exact next_inv (P := z.P) (H := z.H) hTT hleg
    (fun x => root_small (s := ⟨n, hn⟩) L h1 h2 h3 h4 hin hE V.off x) (budget_small z n)

/-- All masses are `q` at the end of a sweep of the run. -/
lemma run_mass_q {ω : z.Om} {n : ℕ} {hn : n + 1 ≤ z.H.m} {st : ℝ → GlobalStageState z.H.L} {cuts : Finset ℝ} {E : ℝ}
    {N : GlobalStageState z.H.L} (V : StageView z T ω n hn st cuts E N) (L : LocalRow z T) (h1 : SoundRow z T)
    (h2 : RetryRow z T) (h3 : FirstNearRow z T) (h4 : JoinRow z T) (hE : E ∈ Ioo z.P.u z.P.v) :
    ∀ i ∈ (sweepRunM ((Ex3 z T).sched ⟨n, hn⟩) ω ((Ex3 z T).dec ω ⟨n, hn⟩ st E) (st E)).st.activeSet,
      (sweepRunM ((Ex3 z T).sched ⟨n, hn⟩) ω ((Ex3 z T).dec ω ⟨n, hn⟩ st E) (st E)).mass i = z.P.q := by
  have hO : SchedOK (Ex3 z T) ω ⟨n, hn⟩ := schedOK_stored ω _
  have hCom := (stageInS3 L h1 h2 h3 h4 V.buf).committed E hE V.off
  have hn' := mem_execCuts_of_prev V.off
  have hbf := (V.buf.1.1 E hE hn').1.buf
  have hTr := sweepTruth_of_entry ((Ex3 z T).sched ⟨n, hn⟩) ω z.facts.small.sweep hbf hO.rule hO.seed
    (V.buf.1.2.sign_cons E hE hn') (V.buf.2.aux E hE hn')
  exact sweepRunM_mass_q _ _ _ _ _ _ _ hO.valid hTr hCom

/-- The size of the resets as a power of the clock. -/
lemma reset_size (z : Hz k) (n : ℕ) :
    budget3 z.H exp3 k.Cθ n + precBd z.H n ≤ (logK k + 16) * z.H.clock n ^ rateExp := by
  have t0 := z.H.clock_pos n
  have l0 := z.H.clock_le_one n
  have hle : z.H.clock (n + 1) ≤ z.H.clock n := clock_succ_le z.H n
  have p3 : ∀ t : ℝ, 0 ≤ t → t ≤ z.H.clock n → t ^ (5000 : ℕ) ≤ z.H.clock n ^ rateExp := fun t ht hts => by
    refine (pow_le_pow_left₀ ht hts _).trans ?_
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge t0 l0 ?_
    unfold rateExp Freedman.aStarPar Freedman.sPar; norm_num
  have p4 := budget3_le_rate z n
  have p5 : precBd z.H n ≤ 16 * z.H.clock n ^ rateExp := by
    unfold precBd
    linarith [p3 _ t0.le le_rfl, p3 _ (z.H.clock_pos (n + 1)).le hle]
  rw [add_mul]
  exact add_le_add p4 p5

/-- **From the end of the sweep of stage `n` to the start of the sweep of stage `n + 1`.** `X` is the weighted potential at the end of the
sweep, for the moduli `av` of the start of stage `n`; the conclusion is for the moduli `av'` of the start of stage `n + 1`. The relative error
is `K C₁^14 η^-2 t^rateExp`; it is assumed to be at most one. -/
theorem pass_step (k : Consts3 ha hab hb) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ (z : Hz k) (T : StoredData z.I) (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
      (h4 : JoinRow z T) (h5 : SecondNearRow z T) (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om) (n : ℕ)
      (hn : n + 1 ≤ z.H.m), Late z n → ∀ {E : ℝ}, E ∈ Ioo z.P.u z.P.v →
      E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ) →
      ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E).pendingSet = ∅ →
      (∀ j (hj : j < (sched (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩).order.length),
        ω ∉ badAt (privFam z.I) (aPass3 k.Cin) stageSign ⟨n, hn⟩ j hj (runAcc3 L h1 h2 h3 h4 h5 G n hn E j)) →
      let st0 := (run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state
      let N := (run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).state E
      let acc := prefixAccM ((Ex3 z T).sched ⟨n, hn⟩) ω ((Ex3 z T).dec ω ⟨n, hn⟩ st0 E) (st0 E) ((Ex3 z T).sched ⟨n, hn⟩).order.length
      let av : Torus3D z.H.L → ℝ := fun i => ‖(st0 E).siteA i‖ + sitC (refP k) * Real.sqrt (z.H.clock n)
      let av' : Torus3D z.H.L → ℝ := fun i => ‖N.siteA i‖ + sitC (refP k) * Real.sqrt (z.H.clock (n + 1))
      ∀ {ι : Type*} [Fintype ι] {Q : CutSys (Torus3D z.H.L) ι} {ρ : Torus3D z.H.L → Torus3D z.H.L → ℝ} {C₁ β η : ℝ}
        {v v' : Torus3D z.H.L → ℝ}, Q.Ok ρ C₁ → Cuts ρ C₁ → (∀ i j, ρ i j ≤ C₁ * Q.tot i j) →
        WOk ρ (Fintype.card (Torus3D z.H.L)) C₁ → 0 < β → β ≤ z.P.q → η ≤ 1 →
        Con (accK (z.H.clock n) acc.st acc.mass * Matrix.diagonal (accB av β acc.st acc.mass)) v η →
        Con (kerSt N * Matrix.diagonal fun i => if i ∈ N.activeSet then av' i ^ 2 * (1 - β / z.P.q) else 0) v' η →
        (∀ i, C₁⁻¹ ≤ v i ∧ v i ≤ C₁) → (∀ i, C₁⁻¹ ≤ v' i ∧ v' i ≤ C₁) →
        K * C₁ ^ 14 * (η⁻¹) ^ 2 * z.H.clock n ^ rateExp ≤ 1 →
        wsum Q.tot (pot (kerSt N) fun i => if i ∈ N.activeSet then av' i ^ 2 * (1 - β / z.P.q) else 0) ≤
          z.P.q * (wsum Q.tot (pot (accK (z.H.clock n) acc.st acc.mass) (accB av β acc.st acc.mass)) +
            K * C₁ ^ 14 * (η⁻¹) ^ 2 * z.H.clock n ^ rateExp *
              (wsum Q.tot (pot (accK (z.H.clock n) acc.st acc.mass) (accB av β acc.st acc.mass)) + Fintype.card (Torus3D z.H.L))) := by
  obtain ⟨C₉, h9, hR9⟩ := finR9 k
  have hs0 := sitC_nonneg k
  have hCA : 0 ≤ (refP k).C_A := (refP k).hcA_pos.le.trans (refP k).hcA_le
  have hcr := (refP k).hcr_pos
  have hlg := logK_nonneg k
  set A := (refP k).C_A + sitC (refP k) with hA
  have hA0 : 0 ≤ A := add_nonneg hCA hs0
  set K₀ := max (max 1 (C₉ ^ 2)) (A ^ 2) with hK₀
  have hK1 : 1 ≤ K₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hK2 : C₉ ^ 2 ≤ K₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hK3 : A ^ 2 ≤ K₀ := le_max_right _ _
  set F := ((refP k).c_r / 2)⁻¹ * (logK k + 16) + 2 * A * (2 * C₉ + sitC (refP k)) with hF
  have hF0 : 0 ≤ F := by positivity
  have hK5 : 0 ≤ K₀ ^ 5 := by positivity
  refine ⟨1 + 104448 * K₀ ^ 5 * F, le_add_of_nonneg_right (by positivity), ?_⟩
  intro z T L h1 h2 h3 h4 h5 G ω n hn hl E hE hc hp hbad st0 N acc av av' ι _ Q ρ C₁ β η v v' hQ hρ hlw hw hβ0 hβq hη1 hcon hcon' hv hv' hsm
  have V : StageView z T ω n hn st0 _ E N := run_stageView L h1 h2 h3 h4 h5 G ω n hn hE hc
  obtain ⟨-, hmA, hNA, hmt, hNt, ⟨y, hy, hFy⟩, y', hy', hFy'⟩ := run_two_resets L h1 h2 h3 h4 h5 G ω n hn hE hc hp hbad
  have R : ResetClose C₉ (st0 E) (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st0 E) N :=
    hR9 z T L h1 h2 h3 h4 h5 G ω n hn hl.one_le hl.lt_lam E hE hc
  obtain ⟨hleg0, hst0⟩ := V.in_legal hE
  obtain ⟨hlegm, -⟩ := V.mid_legal L h1 h2 h3 h4 hE
  obtain ⟨s1, s2⟩ := run_end_inv V L h1 h2 h3 h4 hE
  obtain ⟨m1, m2⟩ := exec_end_kernel (acc := acc) (run_mass_q V L h1 h2 h3 h4 hE) av β rfl (τ := z.H.clock n) rfl
  have hsub : (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st0 E).activeSet ⊆ (st0 E).activeSet := activeSet_sweepEndM_subset _ _ _ _
  have t0 := z.H.clock_pos n
  have t1 := z.H.clock_pos (n + 1)
  have l0 := z.H.clock_le_one n
  have hle : z.H.clock (n + 1) ≤ z.H.clock n := clock_succ_le z.H n
  have hq34 : 3 / 4 < z.P.q := k.hq_lo
  have hq0 : 0 < z.P.q := by linarith
  set x := z.H.clock n ^ rateExp with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos t0 _
  have hsq : Real.sqrt (z.H.clock n) ≤ x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge t0 l0 (by unfold rateExp Freedman.aStarPar Freedman.sPar; norm_num)
  have hsq1 : Real.sqrt (z.H.clock (n + 1)) ≤ Real.sqrt (z.H.clock n) := Real.sqrt_le_sqrt hle
  have hsl : Real.sqrt (z.H.clock n) ≤ 1 := by rw [Real.sqrt_le_one]; exact l0
  have hs1 := Real.sqrt_nonneg (z.H.clock (n + 1))
  have hs2 := Real.sqrt_nonneg (z.H.clock n)
  have hrs := reset_size z n
  have hpb := precBd_nonneg z.H n
  have hC1 := hw.C1
  have hη := hcon.η0
  have c0 : 0 < C₁ := by linarith
  have h90 : 0 ≤ C₉ := zero_le_one.trans h9
  have av0 : ∀ i, 0 ≤ av i := fun i => add_nonneg (norm_nonneg _) (mul_nonneg hs0 hs2)
  have av0' : ∀ i, 0 ≤ av' i := fun i => add_nonneg (norm_nonneg _) (mul_nonneg hs0 hs1)
  have hse : (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st0 E).t = z.H.clock (n + 1) := rfl
  have hmem : ∀ i, i ∈ (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st0 E).activeSet → i ∈ N.activeSet := fun i => (Finset.ext_iff.1 hNA i).2
  have avA : ∀ i ∈ (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st0 E).activeSet, av i ≤ A := fun i hi =>
    add_le_add (hleg0.A_bounds i (hsub hi)).2.1 (mul_le_of_le_one_right hs0 hsl)
  have avA' : ∀ i ∈ (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st0 E).activeSet, av' i ≤ A := fun i hi =>
    add_le_add (V.legal.A_bounds i (hmem i hi)).2.1 (mul_le_of_le_one_right hs0 (hsq1.trans hsl))
  have avδ : ∀ i ∈ (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st0 E).activeSet, |av' i - av i| ≤ (2 * C₉ + sitC (refP k)) * x := fun i hi => by
    have hi' : i ∈ N.activeSet := hmem i hi
    have g1 := R.A_sweep i hi'
    have g2 := R.A_reset i hi'
    rw [hst0] at g1 g2
    have g3 : |sitC (refP k) * Real.sqrt (z.H.clock (n + 1)) - sitC (refP k) * Real.sqrt (z.H.clock n)| ≤ sitC (refP k) * x := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hs0]
      refine mul_le_mul_of_nonneg_left ?_ hs0
      rw [abs_le]; constructor <;> linarith
    have g1' := abs_le.1 g1
    have g2' := abs_le.1 g2
    have g3' := abs_le.1 g3
    change |‖N.siteA i‖ + sitC (refP k) * Real.sqrt (z.H.clock (n + 1)) - (‖(st0 E).siteA i‖ + sitC (refP k) * Real.sqrt (z.H.clock n))| ≤ _
    rw [abs_le]; constructor <;> linarith [g1'.1, g1'.2, g2'.1, g2'.2, g3'.1, g3'.2]
  have hrow : ∀ i ∈ (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st0 E).activeSet, z.H.clock (n + 1) *
      ∑ j ∈ (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st0 E).activeSet, ‖(execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st0 E).fullRes i j‖ ^ 2 ≤ K₀ :=
    fun i hi => by
      have g1 := R.row_se i (hmem i hi)
      rw [hst0, hNA] at g1
      exact ((mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans g1).trans hK2
  have ec : z.P.c_r = (refP k).c_r := rfl
  have hcz : 0 < z.P.c_r := z.P.hcr_pos
  have eε : (z.P.c_r / 2)⁻¹ * ((logK k + 16) * x) + 2 * A * ((2 * C₉ + sitC (refP k)) * x) = F * x := by rw [hF, ec]; ring
  have hη2 : 0 ≤ (η⁻¹) ^ 2 := sq_nonneg _
  have hC14 : C₁ ^ 12 ≤ C₁ ^ 14 := pow_le_pow_right₀ hC1 (by norm_num)
  have hL3 : 3 ≤ HorizonConfig.L (P := z.P) z.H := by have := z.H.hL_ge8; omega
  have key := pass_states (L := HorizonConfig.L (P := z.P) z.H) hL3 (M := accK (z.H.clock n) acc.st acc.mass)
    (B := accB av β acc.st acc.mass) (av := av) (av' := av')
    (q := z.P.q) (β := β) (cr := z.P.c_r / 2) (e₀ := (logK k + 16) * x) (δ₀ := (2 * C₉ + sitC (refP k)) * x) (A := A) (K := K₀)
    hq0 hβ0.le hβq m1 m2 t1 hse hmt hNt (half_pos hcz) s1
    (legal_half hlegm) (legal_half V.legal) s2 hlegm.inv_right V.legal.inv_right
    hNA (by positivity) (fun i => (hy i).trans (mul_le_mul_of_nonneg_left hrs hs1))
    (fun i => (hy' i).trans (mul_le_mul_of_nonneg_left (by linarith) hs1)) hFy hFy' hrow av0 av0' avA avA' hA0 avδ (by positivity) hK3 hK1
    hQ hρ hlw hw le_rfl hη1 hcon hcon' hv hv' (by
      rw [eε]
      refine le_trans ?_ hsm
      have g1 : 26112 * C₁ ^ 12 * K₀ ^ 5 * (η⁻¹) ^ 2 * (F * x) = 26112 * K₀ ^ 5 * F * C₁ ^ 12 * (η⁻¹) ^ 2 * x := by ring
      rw [g1]
      gcongr
      have : 0 ≤ K₀ ^ 5 * F := mul_nonneg hK5 hF0
      linarith)
  refine key.trans ?_
  rw [eε, mul_add z.P.q]
  refine add_le_add le_rfl ?_
  set X := wsum Q.tot (pot (accK (z.H.clock n) acc.st acc.mass) (accB av β acc.st acc.mass)) with hX
  have hX0 : 0 ≤ X := by
    refine wsum_nn (fun a b => Finset.sum_nonneg fun e _ => mul_nonneg (hQ.w0 e) (mul_nonneg (hQ.φ0 e a) (hQ.ψ0 e b))) fun i j => ?_
    have g0 : ∀ i j, 0 ≤ accK (z.H.clock n) acc.st acc.mass i j := fun i j => sq_nonneg _
    exact (g0 i j).trans (hcon.pot_ge g0 i j)
  have hD0 : (0 : ℝ) ≤ Fintype.card (Torus3D z.H.L) := Nat.cast_nonneg _
  have hXD : z.P.q * X + Fintype.card (Torus3D z.H.L) ≤ X + Fintype.card (Torus3D z.H.L) :=
    add_le_add (mul_le_of_le_one_left hX0 z.P.hq_lt1.le) le_rfl
  set W := C₁ ^ 14 * (η⁻¹) ^ 2 * x * (X + Fintype.card (Torus3D z.H.L)) with hW
  have hW0 : 0 ≤ W := by positivity
  have hKF : 0 ≤ K₀ ^ 5 * F := mul_nonneg hK5 hF0
  calc _ ≤ 52224 * C₁ ^ 14 * K₀ ^ 5 * (η⁻¹) ^ 2 * (F * x) * (X + Fintype.card (Torus3D z.H.L)) :=
        mul_le_mul_of_nonneg_left hXD (by positivity)
    _ = 52224 * (K₀ ^ 5 * F) * W := by rw [hW]; ring
    _ ≤ z.P.q * (1 + 104448 * K₀ ^ 5 * F) * W := by
        refine mul_le_mul_of_nonneg_right ?_ hW0
        have g1 : 1 / 2 * (104448 * (K₀ ^ 5 * F)) ≤ z.P.q * (104448 * (K₀ ^ 5 * F)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
    _ = _ := by rw [hW]; ring

end

end Anderson3D.MomRun
