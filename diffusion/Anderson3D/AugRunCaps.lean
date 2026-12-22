import Anderson3D.AugRunStage
import Anderson3D.GapAJoinEnergySched
import Anderson3D.BdrySweepRun

/-!
# (R2), first part: the caps at every prefix of one finished trial

* `runFree_act_anti`: along the exact run of a trial survivors only disappear.
* `farB`, `exists_farB_small`: the change of an entry of the inverse with an endpoint outside the tested region is at
  most `1`, below one clock.
* `capC`: the constant of (R2), a function of the scale constants, the passive cap and the constant of `PreFacts`.
* `preCaps_of_done`: `PreCaps` at every prefix of a trial with the outer bounds. The bound of the entries has three
  cases: the diagonal (from the lag), two sites of the tested region (from the record `W`), one site outside (from the
  resolvent identity and the decay).
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Topology
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapALegalForm Anderson3D.GapA.Exec Anderson3D.GapAJoin
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK PreFacts
open AndersonTools TrialUpdates Filter

noncomputable section

/-! ### Numbers -/

/-- Prefactor of the change of an entry with an endpoint outside the tested region. -/
def farB (K : RowConst) (Ap : ℝ) : ℝ :=
  (2 * K.B_D + (2 * K.B_D) ^ 2 * (2 * Ap)) * (K.N * K.g * (K.N * K.g))

theorem exists_farB_small (p : RowPar) {Ap : ℝ} (hAp : 0 ≤ Ap) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : Clk, (t : ℝ) ≤ t₀ →
      farB (rowK p t) Ap * Real.exp (-((rowK p t).c / 48 * (t : ℝ) ^ (-5 : ℝ))) ≤ 1 := by
  have hN : ExpG fun t => (rowK p t).N :=
    (ExpG.const p.CT_nn).mul (ExpG.rpow_neg (y := 40) (by norm_num))
  have hNg := hN.mul (expG_g p)
  have hCD := p.CD_nn
  have hf : ExpG fun t => farB (rowK p t) Ap :=
    (ExpG.const (c := 2 * p.CD + (2 * p.CD) ^ 2 * (2 * Ap)) (by positivity)).mul (hNg.mul hNg)
  have hc : 0 < p.c₀ / 48 := div_pos p.c₀_pos (by norm_num)
  obtain ⟨t₁, ht₁, h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (hf.tail hc 0)
  refine ⟨t₁ / 2, half_pos ht₁, fun t ht => ?_⟩
  have h1 := h ⟨t.2.1, lt_of_le_of_lt ht (half_lt_self ht₁)⟩ t.2
  rw [Real.rpow_zero] at h1
  refine le_trans (le_of_eq ?_) h1
  have h2 : (rowK p t).c / 48 * (t : ℝ) ^ (-5 : ℝ) = p.c₀ / 48 * (t : ℝ) ^ (-4 : ℝ) := by
    change p.c₀ * (t : ℝ) / 48 * (t : ℝ) ^ (-5 : ℝ) = _
    have h3 : (t : ℝ) ^ (-4 : ℝ) = (t : ℝ) * (t : ℝ) ^ (-5 : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one (t : ℝ)]
      rw [← Real.rpow_add t.2.1]; norm_num
    rw [h3]; ring
  rw [h2]

/-- **The constant of (R2)** for the scale constants, the passive cap `Ap` and the constant `Cp` of `PreFacts`. -/
def capC (cr Cr cA CA Ap Cp : ℝ) : ℝ :=
  Cp + cr⁻¹ + Cr + cA⁻¹ + CA + (Ap + 1) + (CA * Ap + 2) / cA + (Cp + (Cr + Cr / cA)) / cA

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ}
  {σ₀ : Torus3D H.L → Bool} {A_pass : ℝ} {ω : TileOmega P H T}

/-- **Survivors only disappear** along the exact run. -/
lemma runFree_act_anti {j k : ℕ} (h : j ≤ k) :
    (runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.activeSet ⊆
      (runTileFreeM T st0 mass0 σ₀ A_pass j ω).curSt.activeSet := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine Finset.Subset.trans ?_ ih
    change (stepTileExec T A_pass ω (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).curSt.activeSet ⊆ _
    rw [← stepTileExecK_K0]
    exact stepTileExecK_active_subset _ _ _ _ _

/-- **Caps at every prefix of a finished trial.** -/
theorem preCaps_of_done {K : RowConst} {R : RunConst} {Rv η R₁ C_pre C : ℝ} (hF : DoneFit K R T A_pass Rv η)
    {T' : Finset (Torus3D H.L)} (h : DoneTrial K R T A_pass Rv η st0 mass0 σ₀ ω T')
    (hR₁ : ∀ x, x ∉ T.Q_test → ∀ z ∈ T.K_0, R₁ ≤ dR x z)
    (hfar : farB K A_pass * Real.exp (-(K.c / 48 * R₁)) ≤ 1)
    (hMA : K.M_A = P.C_A) (hCρ : K.C_ρ = P.C_r + P.C_r / P.c_A)
    (hC : capC P.c_r P.C_r P.c_A P.C_A A_pass C_pre ≤ C) {k : ℕ} (hk : k ≤ T.numSlots)
    (hpre : PreFacts T A_pass C_pre (runTileFreeM T st0 mass0 σ₀ A_pass k ω)) :
    PreCaps T C (runTileFreeM T st0 mass0 σ₀ A_pass k ω) := by
  have hA0 : 0 ≤ A_pass := zero_le_one.trans hF.A_ge
  have hcap := done_caps zero_lt_one hA0 hF h
  have hCA := C_A_pos P
  have hCr := C_r_pos P
  have hcr := P.hcr_pos
  have hcA := P.hcA_pos
  have hCp : 0 ≤ C_pre := zero_le_one.trans hpre.C_ge
  have ht0 := T.t_pos
  have ht1 : T.t ≤ 1 := H.clock_le_one s
  have q1 : 0 ≤ P.c_r⁻¹ := (inv_pos.2 hcr).le
  have q2 : 0 ≤ P.c_A⁻¹ := (inv_pos.2 hcA).le
  have q3 : 0 ≤ (P.C_A * A_pass + 2) / P.c_A := by positivity
  have q4 : 0 ≤ (C_pre + (P.C_r + P.C_r / P.c_A)) / P.c_A := by positivity
  unfold capC at hC
  have hent := entryCoord_init (by linarith) hF.fits.conv h.sites
  rw [show P.C_A + 2 + 1 = P.C_A + 3 by ring] at hent
  have hI := runTileFreeM_inv T st0 mass0 σ₀ A_pass ω k hk (hcap.no_alarm k hk)
  have hTr := tracked_runTileFreeM T st0 mass0 σ₀ A_pass k ω
  have hiok : ExecOK T (initTileExecStateM T st0 mass0 σ₀) := init_execOK h.entry σ₀
  have hok := hcap.ok k hk
  have hactE : ∀ j, (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass j ω)).act =
      (runTileFreeM T st0 mass0 σ₀ A_pass j ω).curSt.activeSet := fun j => ofAcc_act _ _ _
  have hr0 : runTileFreeM T st0 mass0 σ₀ A_pass 0 ω = initTileExecStateM T st0 mass0 σ₀ := rfl
  set ini := initTileExecStateM T st0 mass0 σ₀ with hini
  set fin := runTileFreeM T st0 mass0 σ₀ A_pass k ω with hfin
  have hiact : ini.curSt.activeSet = st0.activeSet := init_act _ _ _ _
  have hsym : ∀ i j, fin.fullG i j = fin.fullG j i := fun i j => by
    rw [← ofExec_res hok.hHG]; exact MassState.res_symm hF.L3 _ i j
  have hG0 : ∀ i ∈ st0.activeSet, ∀ j ∈ st0.activeSet, ‖ini.fullG i j‖ ≤ A_pass := fun i hi j hj => by
    have h1 := h.entry.pass_le hi hj
    rw [← init_res h.entry σ₀, ofExec_res hiok.hHG] at h1
    exact h1.trans hF.g_le
  -- an endpoint outside the tested region
  have hrem : ∀ i ∈ fin.curSt.activeSet, ∀ j ∈ fin.curSt.activeSet, i ∉ T.Q_test →
      ‖fin.fullG i j‖ ≤ A_pass + 1 := by
    intro i hi j hj hiQ
    have hi0 : i ∈ ini.curSt.activeSet := hTr.act hi
    have hj0 : j ∈ ini.curSt.activeSet := hTr.act hj
    have hop : tilePhysOp T fin = tilePhysOp T ini +
        Matrix.diagonal (fun x => (ofExec T fin).diag x - (ofExec T ini).diag x) := by
      have h1 := MassState.op_sub (ofExec T ini) (ofExec T fin) hTr.E_eq
      rwa [ofExec_op, ofExec_op] at h1
    have hG' := hok.hHG
    rw [hop] at hG'
    have hD0 : ∀ x, x ∉ fin.editedSet → (ofExec T fin).diag x - (ofExec T ini).diag x = 0 := fun x hx => by
      obtain ⟨g1, g2⟩ := hTr.off x hx
      rw [sub_eq_zero]
      have g3 : MassState.CoreEq ((ofExec T fin).site x) ((ofExec T ini).site x) := by
        change MassState.CoreEq (fin.curSt.site x) (ini.curSt.site x)
        rw [g1]; exact MassState.CoreEq.refl _
      refine MassState.diag_congr (M := ofExec T ini) (M' := ofExec T fin) rfl g3 ?_
      have g4 : x ∈ fin.curSt.activeSet ↔ x ∈ ini.curSt.activeSet := by
        simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [g1]
      change (if x ∈ fin.curSt.activeSet then fin.portMass x else 0) =
        if x ∈ ini.curSt.activeSet then ini.portMass x else 0
      by_cases hx' : x ∈ ini.curSt.activeSet
      · rw [ite_eq_left (g4.2 hx'), ite_eq_left hx', g2]
      · rw [ite_eq_right (fun hh => hx' (g4.1 hh)), ite_eq_right hx']
    have hD : ∀ x ∈ fin.editedSet, ‖(ofExec T fin).diag x - (ofExec T ini).diag x‖ ≤ 2 * K.B_D := fun x _ => by
      have g1 := hcap.diag k hk x
      have g2 := hcap.diag 0 (Nat.zero_le _) x
      rw [hr0] at g2
      have e : (ofExec T fin).diag x - (ofExec T ini).diag x =
          ((ofExec T fin).diag x - (ofAcc T.t st0 mass0).diag x) -
            ((ofExec T ini).diag x - (ofAcc T.t st0 mass0).diag x) := by ring
      rw [e]
      refine (norm_sub_le _ _).trans ((add_le_add g1 g2).trans (le_of_eq ?_))
      change 2 * K.B_D / 2 + 2 * K.B_D / 2 = _
      ring
    have hEact : ∀ x ∈ fin.editedSet, x ∈ st0.activeSet := fun x hx => hiact ▸ hTr.edit_act hx
    have hch := resolvent_change_le hiok.hHG hG' hD0 (by have := K.hBD; positivity) hD
      (show 0 ≤ 2 * A_pass by positivity)
      (fun a ha b hb => hcap.mid k hk a (hTr.edit_K0 ha) (hEact a ha) b (hTr.edit_K0 hb) (hEact b hb)) i j
    have hcard : (fin.editedSet.card : ℝ) ≤ K.N :=
      le_trans (by exact_mod_cast Finset.card_le_card hTr.edit_K0) hF.fits.card
    have hdec : ∀ x ∈ st0.activeSet, ∀ y ∈ st0.activeSet, ‖ini.fullG x y‖ ≤
        K.g * Real.exp (-(K.c / 48 * dR x y)) := fun x hx y hy => by
      have g1 := hcap.dec 0 (Nat.zero_le _) x (by rw [hactE, hr0, hiact]; exact hx) y
        (by rw [hactE, hr0, hiact]; exact hy)
      rw [hr0, ofExec_res hiok.hHG] at g1
      exact g1
    have hg := K.g_pos
    have hc48 : 0 ≤ K.c / 48 := div_nonneg K.hc.le (by norm_num)
    have s1 : ∑ a ∈ fin.editedSet, ‖ini.fullG i a‖ ≤ K.N * K.g * Real.exp (-(K.c / 48 * R₁)) := by
      refine (Finset.sum_le_card_nsmul _ _ (K.g * Real.exp (-(K.c / 48 * R₁))) fun a ha => ?_).trans ?_
      · refine (hdec i (hiact ▸ hi0) a (hEact a ha)).trans (mul_le_mul_of_nonneg_left ?_ hg.le)
        exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
          (hR₁ i hiQ a (hTr.edit_K0 ha)) hc48))
      · rw [nsmul_eq_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    have s2 : ∑ b ∈ fin.editedSet, ‖ini.fullG b j‖ ≤ K.N * K.g := by
      refine (Finset.sum_le_card_nsmul _ _ K.g fun b hb => ?_).trans ?_
      · refine (hdec b (hEact b hb) j (hiact ▸ hj0)).trans (mul_le_of_le_one_right hg.le ?_)
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc48 (dR_nonneg _ _)))
      · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard hg.le
    have hB : 0 ≤ 2 * K.B_D + (2 * K.B_D) ^ 2 * (2 * A_pass) := by have := K.hBD; positivity
    have s3 : ‖fin.fullG i j - ini.fullG i j‖ ≤ 1 := by
      refine hch.trans (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul s1 s2
        (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by have := K.hN; positivity)) hB) ?_)
      refine le_trans (le_of_eq ?_) hfar
      unfold farB; ring
    have s4 := norm_sub_norm_le (fin.fullG i j) (ini.fullG i j)
    have s5 := hG0 i (hiact ▸ hi0) j (hiact ▸ hj0)
    linarith
  have hAk : ∀ i ∈ fin.curSt.activeSet, P.c_A ≤ ‖(ofExec T fin).A i‖ := fun i hi => by
    rw [ofExec_A hi]; exact (hpre.A i hi).1
  have hAi : ∀ i ∈ ini.curSt.activeSet, ‖(ofExec T ini).A i‖ ≤ P.C_A := fun i hi => by
    have g1 := (hcap.coord 0 (Nat.zero_le _) i (by rw [hactE, hr0]; exact hi)).1
    rw [hr0] at g1
    exact g1.trans (le_of_eq hMA)
  -- two sites of the tested region
  have hnear : ∀ i ∈ fin.curSt.activeSet, ∀ j ∈ fin.curSt.activeSet, i ≠ j → i ∈ T.Q_test → j ∈ T.Q_test →
      ‖fin.fullG i j‖ ≤ (P.C_A * A_pass + 2) / P.c_A := by
    intro i hi j hj hij hiQ hjQ
    have hi0 : i ∈ ini.curSt.activeSet := hTr.act hi
    have hj0 : j ∈ ini.curSt.activeSet := hTr.act hj
    have h4 := (h.outer.records k hk).W i hiQ j hjQ
    have hw : 1 ≤ wt i j := Real.one_le_rpow
      (by linarith [show (0 : ℝ) ≤ (ResetGeom.torusLinfDist H.L i j : ℝ) from Nat.cast_nonneg _])
      (by unfold Freedman.betaPar; norm_num)
    change ‖fin.recW i j‖ ≤ _ at h4
    rw [hTr.W i hi j hj, wt_eq_weight, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg i j)] at h4
    have h5 : ‖tilePhysW T fin i j - tilePhysW T ini i j‖ ≤ 2 := by
      have g1 : T.t ^ Freedman.sPar ≤ 1 :=
        Real.rpow_le_one ht0.le ht1 (by unfold Freedman.sPar; norm_num)
      have g2 : ‖tilePhysW T fin i j - tilePhysW T ini i j‖ ≤
          wt i j * ‖tilePhysW T fin i j - tilePhysW T ini i j‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hw
      linarith
    have h6 := norm_sub_norm_le (tilePhysW T fin i j) (tilePhysW T ini i j)
    rw [← hok.W_eq hi hj hij, ← hiok.W_eq hi0 hj0 hij] at h6
    have h7 : (ofExec T ini).W i j ≤ P.C_A * A_pass := by
      refine (MassState.W_le hCA.le (hAi i hi0) (hAi j hj0)).trans (mul_le_mul_of_nonneg_left ?_ hCA.le)
      rw [ofExec_res hiok.hHG]; exact hG0 i (hiact ▸ hi0) j (hiact ▸ hj0)
    have h8 : P.c_A * ‖fin.fullG i j‖ ≤ (ofExec T fin).W i j := by
      unfold MassState.W
      rw [ofExec_res hok.hHG]
      have e1 := Real.sqrt_le_sqrt (hAk i hi)
      have e2 := Real.sqrt_le_sqrt (hAk j hj)
      calc _ = Real.sqrt P.c_A * ‖fin.fullG i j‖ * Real.sqrt P.c_A := by
            rw [mul_right_comm, Real.mul_self_sqrt hcA.le]
        _ ≤ _ := by gcongr
    rw [le_div_iff₀ hcA, mul_comm]
    linarith
  have hdiag : ∀ i ∈ fin.curSt.activeSet,
      ‖fin.fullG i i‖ ≤ (C_pre + (P.C_r + P.C_r / P.c_A)) / P.c_A := by
    intro i hi
    have h1 : (ofExec T fin).A i * (ofExec T fin).res i i = (ofExec T fin).U i + (ofExec T fin).rho i := by
      rw [MassState.U_eq]; ring
    have h2 : ‖(ofExec T fin).U i‖ ≤ C_pre := by
      rw [ofExec_U hok.hHG hi]
      refine (hpre.U i hi).trans (mul_le_of_le_one_right hCp ?_)
      exact Real.rpow_le_one ht0.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
    have h3 : ‖(ofExec T fin).rho i‖ ≤ P.C_r + P.C_r / P.c_A :=
      ((hcap.coord k hk i (by rw [hactE]; exact hi)).2).trans (le_of_eq hCρ)
    have h4 := (norm_add_le _ _).trans (add_le_add h2 h3)
    rw [← h1, norm_mul, ofExec_res hok.hHG] at h4
    rw [le_div_iff₀ hcA, mul_comm]
    exact (mul_le_mul_of_nonneg_right (hAk i hi) (norm_nonneg _)).trans h4
  have hCpC : C_pre ≤ C := by linarith
  have hC0 : 0 < C := by linarith
  refine
    { inv := hpre.HG
      symm := by ext i j; exact hsym j i
      mass_rem := fun i hi hia => (rem_untouched hent hI hi (Finset.mem_filter.1 hia).2).2.1
      mass := hpre.mass
      r_im := fun i hi => le_trans ((inv_le_comm₀ hC0 hcr).2 (by linarith)) (hpre.r i hi).1
      r_norm := fun i hi => (hpre.r i hi).2.trans (by linarith)
      A_lo := fun i hi => le_trans ((inv_le_comm₀ hC0 hcA).2 (by linarith)) (hpre.A i hi).1
      A_hi := fun i hi => (hpre.A i hi).2.trans (by linarith)
      entry := fun i hi j hj => ?_
      lag := fun i hi => (hpre.U i hi).trans (mul_le_mul_of_nonneg_right hCpC (Real.rpow_nonneg ht0.le _))
      decay := fun i hi j hj => (hpre.dec i hi j hj).trans ?_ }
  · by_cases hij : i = j
    · subst hij; exact (hdiag i hi).trans (by linarith)
    · by_cases hiQ : i ∈ T.Q_test
      · by_cases hjQ : j ∈ T.Q_test
        · exact (hnear i hi j hj hij hiQ hjQ).trans (by linarith)
        · rw [hsym]; exact (hrem j hj i hi hjQ).trans (by linarith)
      · exact (hrem i hi j hj hiQ).trans (by linarith)
  · have hCp1 : 0 < C_pre := zero_lt_one.trans_le hpre.C_ge
    refine mul_le_mul (div_le_div_of_nonneg_right hCpC ht0.le) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (by positivity)
    rw [neg_mul, neg_mul]
    refine neg_le_neg (mul_le_mul (div_le_div_of_nonneg_left ht0.le hCp1 hCpC) (max_le_max le_rfl ?_)
      (le_max_left _ _) (by positivity))
    have := mul_le_mul_of_nonneg_right hCpC (Real.rpow_nonneg ht0.le (-1.03 : ℝ))
    linarith

end

end Anderson3D.AugSweep
