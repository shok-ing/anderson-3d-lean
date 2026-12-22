import Anderson3D.BdryGauge

/-!
# Boundary values, step (11), part 2: one ordinary sweep changes the physical inverse little

* `res_telescope`: over a `RowSweep`, the change of `res i j` at two survivors is at most the sum of
  the changes in the tiles that test both sites, plus a tail with no volume factor.
* `NoFlip`: at a site which stays coupled the report moves by at most `ε` in each tile, i.e. there
  is no sign reversal. This is a condition on the reports only.
* `RunInputs.res_step`, `RunInputs.res_change`: the bound for the exact run of the whole sweep.
* `RunInputs.fullRes_change`: the same for the full inverses of the entering stage state and of
  `sweepEndM`.
-/

namespace Anderson3D.Bdry

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open AndersonTools

noncomputable section

/-- Tail constant of the change of the inverse. -/
def KG (K : RowConst) : ℝ := K.B * K.g ^ 2 * Zsum K.ν

lemma KG_nonneg (K : RowConst) : 0 ≤ KG K :=
  mul_nonneg (mul_nonneg K.B_nonneg (sq_nonneg _)) K.Z_pos.le

section Abstract

variable {L : ℕ} [NeZero L] {K : RowConst}

/-- **Change of the inverse over a sweep.** -/
theorem res_telescope (Sw : RowSweep K L) {i j : Torus3D L} (hi : i ∈ (Sw.M Sw.n).act)
    (hj : j ∈ (Sw.M Sw.n).act) (D : ℕ → ℝ)
    (hD : ∀ k < Sw.n, i ∈ Sw.Q k → j ∈ Sw.Q k →
      ‖(Sw.M (k + 1)).res i j - (Sw.M k).res i j‖ ≤ D k) :
    ‖(Sw.M Sw.n).res i j - (Sw.M 0).res i j‖ ≤
      (∑ k ∈ Sw.near2 i j, D k) + 2 * KG K * Sw.tau := by
  let e : Torus3D L → ℕ → ℝ := fun x k => if x ∈ Sw.Q k then 0 else expSum K.ν (Sw.S k) x
  have he : ∀ x k, 0 ≤ e x k := fun x k => by
    dsimp only [e]; split_ifs
    · exact le_rfl
    · exact expSum_nonneg _ _ _
  have hesum : ∀ (x : Torus3D L) (J : Finset ℕ), J ⊆ Finset.range Sw.n →
      ∑ k ∈ J, e x k ≤ Sw.tau := fun x J hJ => by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hJ fun k _ _ => he x k) ?_
    refine le_trans (le_of_eq ?_) (Sw.sum_far_le x)
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => by dsimp only [e]; split_ifs <;> rfl
  have hν := K.ν_pos
  have hK := KG_nonneg K
  have h := telescope_le (fun k => ‖(Sw.M k).res i j - (Sw.M 0).res i j‖) D
    (fun k => KG K * (e i k + e j k)) (fun k => i ∈ Sw.Q k ∧ j ∈ Sw.Q k) Sw.n
    (fun k hk hQ => by
      have h1 := hD k hk hQ.1 hQ.2
      have h2 := norm_add_le ((Sw.M (k + 1)).res i j - (Sw.M k).res i j)
        ((Sw.M k).res i j - (Sw.M 0).res i j)
      rw [sub_add_sub_cancel] at h2
      linarith)
    (fun k hk hQ => by
      have h1 := (Sw.step k hk).res_change (Sw.isUnit_all (by omega)) (Sw.isUnit_all (by omega))
        (Sw.decay_all (by omega)) (Sw.act_anti (by omega) le_rfl hi)
        (Sw.act_anti (by omega) le_rfl hj)
      have h2 := norm_add_le ((Sw.M (k + 1)).res i j - (Sw.M k).res i j)
        ((Sw.M k).res i j - (Sw.M 0).res i j)
      rw [sub_add_sub_cancel] at h2
      have hB : 0 ≤ K.B * K.g ^ 2 := mul_nonneg K.B_nonneg (sq_nonneg _)
      have hmono := fun x => expSum_mono (show K.ν ≤ 2 * K.ν by linarith) (Sw.S k) x
      have hpr : expSum (2 * K.ν) (Sw.S k) i * expSum (2 * K.ν) (Sw.S k) j ≤
          Zsum K.ν * (e i k + e j k) := by
        have hz : ∀ x, expSum (2 * K.ν) (Sw.S k) x ≤ Zsum K.ν := fun x =>
          (hmono x).trans (expSum_le_Zsum hν _ x)
        have ni := expSum_nonneg (2 * K.ν) (Sw.S k) i
        have nj := expSum_nonneg (2 * K.ν) (Sw.S k) j
        have hZp := K.Z_pos.le
        by_cases hiQ : i ∈ Sw.Q k
        · have hjQ : j ∉ Sw.Q k := fun hc => hQ ⟨hiQ, hc⟩
          have h3 : e j k = expSum K.ν (Sw.S k) j := by dsimp only [e]; rw [ite_eq_right hjQ]
          calc _ ≤ Zsum K.ν * e j k := mul_le_mul (hz i) (h3 ▸ hmono j) nj hZp
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [he i k]) hZp
        · have h3 : e i k = expSum K.ν (Sw.S k) i := by dsimp only [e]; rw [ite_eq_right hiQ]
          rw [mul_comm]
          calc _ ≤ Zsum K.ν * e i k := mul_le_mul (hz j) (h3 ▸ hmono i) ni hZp
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [he j k]) hZp
      have h4 := mul_le_mul_of_nonneg_left hpr hB
      have h5 : K.B * K.g ^ 2 * (Zsum K.ν * (e i k + e j k)) = KG K * (e i k + e j k) := by
        unfold KG; ring
      linarith)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sub_self, norm_zero, zero_add] at h
  have h1 := hesum i _ (Finset.filter_subset (fun k => ¬ (i ∈ Sw.Q k ∧ j ∈ Sw.Q k)) _)
  have h2 := hesum j _ (Finset.filter_subset (fun k => ¬ (i ∈ Sw.Q k ∧ j ∈ Sw.Q k)) _)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hK
  unfold RowSweep.near2
  linarith

end Abstract

variable {P : ScaleParams} {H : HorizonConfig P} {s : ℕ}

/-- The gauge factor is one, up to the change of the report of a site which stays coupled. -/
lemma gf_sub_one_le {l : ℕ} {T : TileConfig P H s l} {K : RowConst} {R : RunConst}
    {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ} (hE : EntryOK K R T.t st0 mass0)
    (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) {i : Torus3D H.L}
    (hi : i ∈ (runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.activeSet) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ((runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.site i).kind = .coupled →
      |((runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.site i).a - (st0.site i).a| ≤ ε) :
    ‖gf (initTileExecStateM T st0 mass0 σ₀) (runTileFreeM T st0 mass0 σ₀ A_pass k ω) i - 1‖ ≤
      ε * R.C_r := by
  have hG := gauge_runTileFreeM hE σ₀ A_pass k ω i hi
  unfold gf
  split_ifs with hk
  · obtain ⟨-, hs⟩ := init_site_coupled hk
    rw [hs]
    rw [hs] at hk
    have h1 := h (by rw [hG.kind, hs, hk])
    have h2 := ((hE.site i).cpl hk).2.1
    rw [show ∀ z : ℂ, 1 - z - 1 = -z from fun z => by ring, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul h1 h2 (norm_nonneg _) hε
  · rw [sub_self, norm_zero]; exact mul_nonneg hε R.C_r_nn

/-- Change of the inverse in one tile whose reports move by at most `ε`. -/
def incG (K : RowConst) (R : RunConst) (ε : ℝ) : ℝ :=
  (2 * K.t ^ Freedman.sPar + K.C_ρ * (ε * R.C_r)) / R.m + 3 * (ε * R.C_r) * max R.g (R.W₀ / R.m)

lemma incG_nn (K : RowConst) (R : RunConst) {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ incG K R ε := by
  have h1 := Real.rpow_pos_of_pos K.ht Freedman.sPar
  have h2 := R.m_pos; have h3 := R.C_r_nn; have h4 := K.hCρ
  have h5 : 0 ≤ max R.g (R.W₀ / R.m) := le_max_of_le_right (div_nonneg R.W₀_nn h2.le)
  unfold incG; positivity

/-- One committed trial. -/
theorem trial_res {l : ℕ} {T : TileConfig P H s l} {K : RowConst} {R : RunConst}
    {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ} {σ₀ : Torus3D H.L → Bool} {A_pass : ℝ}
    {ω : TileOmega P H T} (h : TrialData K R T st0 mass0 σ₀ A_pass ω)
    (hE : EntryOK K R T.t st0 mass0) {i j : Torus3D H.L} (hiQ : i ∈ T.Q_test) (hjQ : j ∈ T.Q_test)
    (hi : i ∈ (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).curSt.activeSet)
    (hj : j ∈ (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).curSt.activeSet)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε * R.C_r ≤ 1)
    (hai : ((runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).curSt.site i).kind = .coupled →
      |((runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).curSt.site i).a - (st0.site i).a| ≤ ε)
    (haj : ((runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).curSt.site j).kind = .coupled →
      |((runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω).curSt.site j).a - (st0.site j).a| ≤ ε) :
    ‖(ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass T.numSlots ω)).res i j -
      (ofAcc T.t st0 mass0).res i j‖ ≤ incG K R ε := by
  have hrec := h.outer.records T.numSlots le_rfl
  have hact : (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω).curSt.activeSet = st0.activeSet :=
    init_act T st0 mass0 σ₀
  rw [hact] at hrec
  exact tile_res hE σ₀ ω h.exit.ok (h.site hE.site) hrec hiQ hjQ hi hj hε1
    (gf_sub_one_le hE σ₀ A_pass _ ω hi hε hai) (gf_sub_one_le hE σ₀ A_pass _ ω hj hε haj)

section Run

variable {Ω : Type} (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k)
  (st0 : GlobalStageState H.L)

/-- No sign reversal at `i` during the sweep: while the site stays coupled its report moves by at
most `ε` in each tile. -/
def NoFlip (i : Torus3D H.L) (ε : ℝ) : Prop :=
  ∀ k < sch.order.length, ((runM sch ω d st0 (k + 1)).site i).kind = .coupled →
    |((runM sch ω d st0 (k + 1)).site i).a - ((runM sch ω d st0 k).site i).a| ≤ ε

variable {sch ω d st0} {K : RowConst} {R : RunConst} {M_ov Rd : ℕ} {H_in C_in : ℝ}

/-- One tile of the exact run. -/
theorem res_step (h : RunInputs sch ω d st0 K R M_ov Rd H_in C_in) {k : ℕ}
    (hk : k < sch.order.length) {i j : Torus3D H.L} (hiQ : i ∈ runTest sch d k)
    (hjQ : j ∈ runTest sch d k) (hi : i ∈ (runM sch ω d st0 (k + 1)).act)
    (hj : j ∈ (runM sch ω d st0 (k + 1)).act) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε * R.C_r ≤ 1)
    (hai : NoFlip sch ω d st0 i ε) (haj : NoFlip sch ω d st0 j ε) :
    ‖(runM sch ω d st0 (k + 1)).res i j - (runM sch ω d st0 k).res i j‖ ≤ incG K R ε := by
  have hE := h.entry_all k hk.le
  have hD := h.data k hk hE
  have hai' := hai k hk
  have haj' := haj k hk
  rw [runM_succ hk] at hi hj hai' haj' ⊢
  unfold runTest at hiQ hjQ
  rw [dite_eq_left hk] at hiQ hjQ
  unfold runM at hai' haj' ⊢
  set acc := prefixAccM sch ω d st0 k with hacc
  set q := sch.order[k] with hq
  unfold StepData at hD
  unfold stepTest at hiQ hjQ
  cases hacp : (d q).accept
  · cases hr : (d q).retry with
    | none =>
      rw [hacp, hr] at hiQ
      exact absurd hiQ (Finset.notMem_empty _)
    | some ω' =>
      rw [hacp, hr] at hiQ hjQ hD
      have hD' : TrialData K R (sch.retryCfg q) (rollbackM sch acc q) acc.mass
        (sch.signOf (rollbackM sch acc q)) sch.A_pass ω' := hD
      have hE' : EntryOK K R (sch.retryCfg q).t (rollbackM sch acc q) acc.mass := hE.markPending _
      have hEq : (retryEndM sch acc q ω').curSt.E = (rollbackM sch acc q).E :=
        (tracked_runTileFreeM (sch.retryCfg q) (rollbackM sch acc q) acc.mass
        (sch.signOf (rollbackM sch acc q)) sch.A_pass (sch.retryCfg q).numSlots ω').E_eq
      have ha0 : ∀ x, ((rollbackM sch acc q).site x).a = (acc.st.site x).a := fun x =>
        (markPending_core acc.st _ x).1.2.1
      have hs := (same_markPending (H.clock s) acc.st (hardAddM sch acc q) acc.mass).res_eq
      rw [tileStepM_retry sch ω acc q (d q) hacp ω' hr] at hi hj hai' haj' ⊢
      unfold accM at hi hj hai' haj' ⊢
      dsimp only at hi hj hai' haj' ⊢
      rw [ofAcc_act] at hi hj
      rw [ofAcc_run _ (rollbackM sch acc q) (retryEndM sch acc q ω').curSt hEq]
      have h1 := trial_res hD' hE' hiQ hjQ hi hj hε hε1
        (fun hc => by rw [ha0]; exact hai' hc) (fun hc => by rw [ha0]; exact haj' hc)
      have h2 : (ofAcc (sch.retryCfg q).t (rollbackM sch acc q) acc.mass).res =
          (ofAcc (H.clock s) acc.st acc.mass).res := hs
      rw [h2] at h1
      exact h1
  · rw [hacp] at hiQ hjQ hD
    have hD' : TrialData K R (sch.cfg q) acc.st acc.mass (sch.signOf acc.st) sch.A_pass
      (sch.seed q ω) := hD
    have hE' : EntryOK K R (sch.cfg q).t acc.st acc.mass := hE
    have hEq : (mainEndM sch ω acc q).curSt.E = acc.st.E :=
      (tracked_runTileFreeM (sch.cfg q) acc.st acc.mass (sch.signOf acc.st) sch.A_pass
      (sch.cfg q).numSlots (sch.seed q ω)).E_eq
    rw [tileStepM_accept sch ω acc q (d q) hacp] at hi hj hai' haj' ⊢
    unfold accM at hi hj hai' haj' ⊢
    dsimp only at hi hj hai' haj' ⊢
    rw [ofAcc_act] at hi hj
    rw [ofAcc_run _ acc.st (mainEndM sch ω acc q).curSt hEq]
    exact trial_res hD' hE' hiQ hjQ hi hj hε hε1 hai' haj'

/-- **The ordinary sweep changes every entry of the physical inverse at two survivors without a
sign reversal by `O(t^s)`**, plus the tail of the far tiles. -/
theorem res_change (h : RunInputs sch ω d st0 K R M_ov Rd H_in C_in) {i j : Torus3D H.L}
    (hi : i ∈ (sweepRunM sch ω d st0).st.activeSet)
    (hj : j ∈ (sweepRunM sch ω d st0).st.activeSet) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε * R.C_r ≤ 1)
    (hai : NoFlip sch ω d st0 i ε) (haj : NoFlip sch ω d st0 j ε) :
    ‖(accM sch (sweepRunM sch ω d st0)).res i j - (runM sch ω d st0 0).res i j‖ ≤
      M_ov * incG K R ε + 2 * KG K * runTau K M_ov Rd := by
  have hM : h.sweep.M h.sweep.n = accM sch (sweepRunM sch ω d st0) := by
    change runM sch ω d st0 sch.order.length = _
    unfold runM; rw [prefixAccM_length]
  have hact : (h.sweep.M h.sweep.n).act = (sweepRunM sch ω d st0).st.activeSet := by
    rw [hM]; exact ofAcc_act _ _ _
  rw [← hact] at hi hj
  have h1 := res_telescope h.sweep hi hj (fun _ => incG K R ε) (fun k hk hiQ hjQ =>
    res_step h hk hiQ hjQ (h.sweep.act_anti hk le_rfl hi) (h.sweep.act_anti hk le_rfl hj)
      hε hε1 hai haj)
  rw [hM] at h1
  refine h1.trans (add_le_add ?_ le_rfl)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h.sweep.near2_card i j) (incG_nn K R hε)

/-- **The same for the full inverses of the entering stage state and of the post-sweep state.** -/
theorem fullRes_change (h : RunInputs sch ω d st0 K R M_ov Rd H_in C_in)
    (hq : ∀ i ∈ (sweepRunM sch ω d st0).st.activeSet, (sweepRunM sch ω d st0).mass i = P.q)
    {i j : Torus3D H.L} (hi : i ∈ (sweepRunM sch ω d st0).st.activeSet)
    (hj : j ∈ (sweepRunM sch ω d st0).st.activeSet) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε * R.C_r ≤ 1)
    (hai : NoFlip sch ω d st0 i ε) (haj : NoFlip sch ω d st0 j ε) :
    ‖(sweepEndM sch ω d st0).fullRes i j - st0.fullRes i j‖ ≤
      M_ov * incG K R ε + 2 * KG K * runTau K M_ov Rd := by
  have h1 := res_change h hi hj hε hε1 hai haj
  have h2 := (h.sweep_ends hq).exit.res_eq
  have h3 := (h.sweep_ends hq).entry.res_eq
  have hM : h.sweep.M h.sweep.n = accM sch (sweepRunM sch ω d st0) := by
    change runM sch ω d st0 sch.order.length = _
    unfold runM; rw [prefixAccM_length]
  rw [hM] at h2
  rw [← h2, ← h3]
  exact h1

end Run

end

end Anderson3D.Bdry
