import Anderson3D.AugSweepBad

/-!
# The augmented sweep, part 28: the finished run has the data of the deterministic estimate

The deterministic part of the sweep estimate, for the finished run.

* **`run_runSweep`**: for constants `c` with `ViolRows c`, at every late stage of every horizon with a clock below a
  threshold, at every sample and every energy off `excE`, the sweep of `Dens.run3` satisfies `RunSweep` with
  `ε = t^a₂`. Its inputs: legality of the entering state (`StageView.in_legal`), the commits (`StageMap3.committed`),
  (R2) and (R8) from `ViolRows`, (R9) from `finR9`, the masses at the end from `sweepRunM_mass_q`.
The constant and the threshold depend on `c` only.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.GapA.Exec Anderson3D.GapAL
open Anderson3D.Stage0Discharge Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.FullAssemblyRepaired3 Anderson3D.Dens Anderson3D.Bdry
open Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open AndersonTools

noncomputable section

set_option linter.unusedSectionVars false

/-- A property of all small clocks holds below a threshold. -/
lemma exists_thresh {Q : ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), Q t) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t ≤ t₀ → Q t := by
  obtain ⟨u, hu, h1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  exact ⟨u, hu, fun t h0 ht => h1 ⟨h0, ht⟩⟩

lemma ev_mul_rpow (C : ℝ) {e : ℝ} (he : 0 < e) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), C * t ^ e < δ := by
  have h1 : Tendsto (fun t : ℝ => C * t ^ e) (𝓝[>] 0) (𝓝 (C * 0)) := by
    refine Tendsto.const_mul _ ?_
    have h2 := (Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto
    rw [Real.zero_rpow he.ne'] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  rw [mul_zero] at h1
  exact h1.eventually_lt_const hδ

lemma ev_mul (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), C * t < δ := by
  filter_upwards [ev_mul_rpow C one_pos hδ] with t ht
  rwa [Real.rpow_one] at ht

/-- The error of the stored modulus at a legal boundary. -/
lemma convErr_of_legal {P : ScaleParams} {H : HorizonConfig P} {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}
    (h : LegalStageBoundary P H η st) (ht1 : st.t ≤ 1) {i : Torus3D H.L} (hi : i ∈ st.activeSet) :
    ConvErr st.t ((2 * P.M_aux + 2 * P.C_r + 1) * st.t ^ (5000 : ℕ)) (st.site i) := by
  intro _
  have ht0 : 0 ≤ st.t := by rw [h.t_eq]; exact (H.clock_pos _).le
  set r := (st.site i).rExact
  set r' := (st.site i).rStored
  set a := (st.site i).a
  have h1 : ‖r' - r‖ ≤ st.t ^ (5000 : ℕ) := h.stored_prec i hi
  have h2 : ‖r‖ ≤ P.C_r := (h.r_bounds i hi).2.2
  have h3 : |a| ≤ P.M_aux := h.a_bound i hi
  have h4 : st.t ^ (5000 : ℕ) ≤ 1 := pow_le_one₀ ht0 ht1
  have h5 : 0 ≤ st.t ^ (5000 : ℕ) := pow_nonneg ht0 _
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have e : Replay.A_coupled a st.t r' - Replay.A_coupled a st.t r = (r' - r) * (2 * (a : ℂ) - st.t * ((r' - r) + 2 * r)) := by
    unfold Replay.A_coupled; ring
  rw [e, norm_mul, mul_comm]
  refine mul_le_mul ?_ h1 (norm_nonneg _) (by linarith [abs_nonneg a, norm_nonneg r])
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg ht0]
  have h6 : ‖(r' - r) + 2 * r‖ ≤ 1 + 2 * P.C_r := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]; norm_num; linarith
  have h7 : st.t * ‖(r' - r) + 2 * r‖ ≤ 1 + 2 * P.C_r :=
    (mul_le_of_le_one_left (norm_nonneg _) ht1).trans h6
  norm_num
  linarith

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {c : Consts4 ha hab hb}

/-- **The finished run has the data of the deterministic estimate.** -/
theorem run_runSweep (V : ViolRows c) :
    ∃ C t₀ : ℝ, 1 ≤ C ∧ 0 < t₀ ∧ ∀ (z : Hz c.k) {N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ}
      {n₀ : ReplayNode z.H.L z.P.Nc z.H.m → ℕ} (G₀ : DagRow z (stdT c.k c.D z) N n₀)
      (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) c.k.KS) (n : ℕ) (hn : n + 1 ≤ z.H.m), 1 ≤ n →
      z.H.clock n ^ Freedman.aPar < z.H.lam → z.H.clock n ≤ t₀ → ∀ E ∈ Ioo z.P.u z.P.v, E ∉ excE V z G₀ G → ∀ ω : z.Om,
      let st := (runOf (V.rows z) G ω n (Nat.le_of_succ_le hn)).state
      RunSweep C (z.H.clock n ^ rateExp) (sched (privFam z.I) (aPass3 c.k.Cin) stageSign ⟨n, hn⟩) ω
        ((Ex3 z (stdT c.k c.D z)).dec ω ⟨n, hn⟩ st E) (st E) ((runOf (V.rows z) G ω (n + 1) hn).state E) ∧
      RemovedLe C (st E) ((runOf (V.rows z) G ω (n + 1) hn).state E) := by
  obtain ⟨C₂, h2, hcaps⟩ := V.r2
  obtain ⟨C₈, h8, hrem⟩ := V.r8
  obtain ⟨C₉, h9, hclose⟩ := finR9 c.k
  set P₀ := refP c.k with hP₀
  set C := max (max C₂ (max C₈ C₉)) (max (max P₀.c_r⁻¹ P₀.C_r) (max P₀.c_A⁻¹ P₀.C_A)) with hC
  have hC1 : 1 ≤ C := h2.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hC0 : 0 < C := by linarith
  set K := 2 * P₀.M_aux + 2 * P₀.C_r + 1 with hK
  have hK0 : 0 ≤ K := by
    have h1 := P₀.hMaux_pos
    have h3 := P₀.hcr_pos.trans_le P₀.hcr_le
    linarith
  obtain ⟨t₀, ht₀, hsmall⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t, 0 < t → t ≤ t₀ → PivSmall C t ∧ K * t ≤ 1 := by
    refine exists_thresh ?_
    have e1 := ev_mul (C ^ 2) (δ := 1 / 4) (by norm_num)
    have e2 := ev_mul_rpow (C ^ 3) (e := Freedman.aStarPar)
      (by unfold Freedman.aStarPar Freedman.sPar; norm_num) (δ := 1 / 4) (by norm_num)
    filter_upwards [e1, e2, ev_mul (C ^ 4) one_pos, ev_mul K one_pos] with t h1 h2 h3 h4
    exact ⟨⟨by linarith, by linarith⟩, h4.le⟩
  refine ⟨C, t₀, hC1, ht₀, ?_⟩
  intro z N n₀ G₀ G n hn hn1 hlate htt E hE hoff ω st
  have hc := excE_cuts V z G₀ G hoff ω (n + 1) hn
  have W := run_stageView (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join (c.second z) G ω
    n hn hE hc
  change StageView z (stdT c.k c.D z) ω n hn st _ E _ at W
  obtain ⟨hleg, hst⟩ := W.in_legal hE
  have t0 := z.H.clock_pos n
  have l0 := z.H.clock_le_one n
  obtain ⟨hsm, hKt⟩ := hsmall _ t0 htt
  have hO : SchedOK (Ex3 z (stdT c.k c.D z)) ω ⟨n, hn⟩ := schedOK_stored ω _
  have hCom := (stageInS3 (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join
    W.buf).committed E hE W.off
  have hn' := mem_execCuts_of_prev W.off
  have hb := (W.buf.1.1 E hE hn').1.buf
  have hTr := sweepTruth_of_entry ((Ex3 z (stdT c.k c.D z)).sched ⟨n, hn⟩) ω z.facts.small.sweep hb hO.rule hO.seed
    (W.buf.1.2.sign_cons E hE hn') (W.buf.2.aux E hE hn')
  have hR9 := hclose z _ (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join (c.second z) G
    ω n hn hn1 hlate E hE hc
  have hR8 := hrem z _ (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join (c.second z) G
    ω n hn E hE hc
  have hR2 := hcaps z _ (c.loc z) (V.rows z).sound (V.rows z).retry (firstNear_std c z) (V.rows z).join (c.second z) G
    ω n hn E hE hc
  have ht0' : 0 ≤ (st E).t := by rw [hst]; exact t0.le
  have m1 : C₂ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have m2 : C₈ ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have m3 : C₉ ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have m4 : P₀.c_r⁻¹ ≤ C := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have m5 : P₀.C_r ≤ C := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have m6 : P₀.c_A⁻¹ ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have m7 : P₀.C_A ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hrm := hR8.mono m2 ht0'
  refine ⟨⟨?_, hst, hCom, hR2.mono (zero_lt_one.trans_le h2) m1, hsm, Real.rpow_nonneg t0.le _,
    (Real.rpow_le_one t0.le l0 rateExp_pos.le).trans hC1, fun y hy => ?_,
    sweepRunM_mass_q _ _ _ _ _ _ _ hO.valid hTr hCom, hrm.sub, hR9.mono (zero_le_one.trans h9) m3 ht0'⟩, hrm⟩
  · refine bdryOK_of_legal hleg hC1 ((inv_le_comm₀ hC0 P₀.hcr_pos).2 m4) m5 ((inv_le_comm₀ hC0 P₀.hcA_pos).2 m6) m7 ?_
    rw [hst]
    have h3 := hsm.lag
    have h4 : 0 ≤ C ^ 3 * z.H.clock n ^ Freedman.aStarPar := by positivity
    linarith
  · have h3 := convErr_of_legal hleg (by rw [hst]; exact l0) hy
    rw [hst] at h3
    refine fun hk => (h3 hk).trans ?_
    change K * z.H.clock n ^ (5000 : ℕ) ≤ _
    have h4 : z.H.clock n ^ (5000 : ℕ) ≤ z.H.clock n * z.H.clock n ^ rateExp := by
      nth_rewrite 2 [← Real.rpow_one (z.H.clock n)]
      rw [← Real.rpow_add t0, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_ge t0 l0 ?_
      unfold rateExp Freedman.aStarPar Freedman.sPar; norm_num
    have h5 : 0 ≤ z.H.clock n ^ rateExp := Real.rpow_nonneg t0.le _
    calc _ ≤ K * (z.H.clock n * z.H.clock n ^ rateExp) := mul_le_mul_of_nonneg_left h4 hK0
      _ = K * z.H.clock n * z.H.clock n ^ rateExp := by ring
      _ ≤ 1 * z.H.clock n ^ rateExp := mul_le_mul_of_nonneg_right hKt h5
      _ = _ := one_mul _

end

end Anderson3D.AugSweep
