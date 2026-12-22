import Anderson3D.GapAPreRow

/-!
# Part A, prestates: caps on every row at every unstopped prefix

* `EntryRows`: the entry caps of lag, fourth sum, weighted defect and weighted pairs.
* `TailSmall`: the exponential tail of the edited sites beyond the buffer `t^-5` is below the caps.
* `caps_prefix`: the caps at the prefix; tested rows from the stopping rule, the others from the
  exponential decay of the inverse.
* `exp_tail`: the two-sided exponential bound of the inverse in the form of the prestate condition.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open Anderson3D.GapALegal
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- Caps of the rows at tile entry. -/
structure EntryRows (T : TileConfig P H s l) (C_e : ℝ) (b : TileExecState P H T) : Prop where
  U : ∀ i ∈ b.curSt.activeSet, ‖tileDiagU T b i‖ ≤ C_e * T.t ^ Freedman.aStarPar
  H4 : ∀ i ∈ b.curSt.activeSet, TrialUpdates.rowFourthSumH (tilePhysH T b) i ≤ C_e * T.Hscale
  /-- Weaker than an entry bound `C * t^r` once `t^d_col` is small. -/
  S_test : ∀ i ∈ T.Q_test, i ∈ b.curSt.activeSet →
    TrialUpdates.weightedDefectS (tilePhysH T b) (tileDiagU T b) i ≤ 3 * T.t ^ (T.rExp - P.d_col)
  S_strip : ∀ i ∈ b.curSt.activeSet, i ∉ T.Q_test →
    (∃ x ∈ T.Q_test, (ResetGeom.torusLinfDist H.L i x : ℝ) ≤ T.t ^ (-3 : ℝ)) →
    TrialUpdates.weightedDefectS (tilePhysH T b) (tileDiagU T b) i ≤ C_e * T.M0
  W : ∀ i ∈ b.curSt.activeSet, ∀ j ∈ b.curSt.activeSet, i ≠ j →
    torusSpatialWeight H.L i j * ‖tilePhysW T b i j‖ ≤ C_e

/-- The tail beyond the buffer. -/
def tailOf (K : RowConst) (T : TileConfig P H s l) : ℝ :=
  K.N * Real.exp (-(K.ν * T.t ^ (-5 : ℝ)))

/-- The tail is below every cap. -/
structure TailSmall (K : RowConst) (T : TileConfig P H s l) : Prop where
  U : K.KU * tailOf K T ≤ T.t ^ Freedman.aStarPar
  H4 : K.KH * tailOf K T ≤ T.Hscale
  S2 : K.KS * tailOf K T ≤ T.M0
  W : K.KW * tailOf K T ≤ 1

/-- Rows outside the tested region see the edited sites through the tail. -/
lemma expSum_tail {K : RowConst} {b : TileExecState P H T}
    (hN : (T.K_0.card : ℝ) ≤ K.N)
    (hbuf : ∀ i, i ∉ T.Q_test → ∀ z ∈ T.K_0, T.t ^ (-5 : ℝ) ≤ dR i z) {i : Torus3D H.L}
    (hi : i ∉ T.Q_test) : expSum K.ν (editS b) i ≤ tailOf K T := by
  unfold expSum tailOf
  have h1 : ∀ a ∈ editS b, Real.exp (-(K.ν * dR i a)) ≤ Real.exp (-(K.ν * T.t ^ (-5 : ℝ))) :=
    fun a ha => Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (hbuf i hi a (Finset.mem_inter.mp ha).1) K.ν_pos.le))
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hN) (Real.exp_pos _).le
  exact_mod_cast Finset.card_le_card Finset.inter_subset_left

/-- Caps of the rows at a prefix. -/
structure RowCaps (T : TileConfig P H s l) (C : ℝ) (st : TileExecState P H T) : Prop where
  W : ∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet,
    torusSpatialWeight H.L i j * ‖tilePhysW T st i j‖ ≤ C
  U : ∀ i ∈ st.curSt.activeSet, ‖tileDiagU T st i‖ ≤ C * T.t ^ Freedman.aStarPar
  H4 : ∀ i ∈ st.curSt.activeSet, TrialUpdates.rowFourthSumH (tilePhysH T st) i ≤ C * T.Hscale
  S_test : ∀ i ∈ T.Q_test, i ∈ st.curSt.activeSet →
    TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i ≤ T.Mcap
  S_strip : ∀ i ∈ st.curSt.activeSet, i ∉ T.Q_test →
    (∃ x ∈ T.Q_test, (ResetGeom.torusLinfDist H.L i x : ℝ) ≤ T.t ^ (-3 : ℝ)) →
    TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i ≤ C * T.M0

lemma linf_symm (i j : Torus3D H.L) :
    ResetGeom.torusLinfDist H.L i j = ResetGeom.torusLinfDist H.L j i := by
  simp only [StageState.torusLinfDist_reset_eq_sweep]; exact SweepCommit.torusLinfDist_symm H.L _ _

lemma weight_self (i : Torus3D H.L) : torusSpatialWeight H.L i i = 1 := by
  have h : ResetGeom.torusLinfDist H.L i i = 0 := by
    simp [ResetGeom.torusLinfDist, ResetGeom.zmodDist]
  change (1 + (ResetGeom.torusLinfDist H.L i i : ℝ)) ^ Freedman.betaPar = 1
  rw [h]; simp

/-- Diagonal entries of `W`: the lag, plus `r/ℓ` at an auxiliary site. -/
lemma physW_self_le {K : RowConst} {st : TileExecState P H T} (hm : MatCore st)
    (hC : CoordOK K (msOf st)) {i : Torus3D H.L} (hi : i ∈ st.curSt.activeSet) :
    ‖tilePhysW T st i i‖ ≤ ‖tileDiagU T st i‖ + K.C_ρ := by
  have hsq := hm.sqA i hi
  have hAG : st.sqrtA i * st.fullG i i * st.sqrtA i = tileSiteA T st i * st.fullG i i := by
    rw [← hsq]; ring
  have hU : tileDiagU T st i = tileSiteA T st i * st.fullG i i - (msOf st).rho i := by
    rw [← msOf_U hm, MassState.U_eq, msOf_res hm]; rfl
  have hrho := (hC i hi).2.1
  by_cases hk : (st.curSt.site i).kind = .coupled
  · have : tilePhysW T st i i = tileDiagU T st i := by
      have hr : (msOf st).rho i = (st.curSt.site i).rExact := by
        unfold MassState.rho; exact ite_eq_left hk
      rw [hU, hr]
      unfold tilePhysW TrialUpdates.physW
      rw [hAG]; simp [hk]
    rw [this]; linarith [K.hCρ]
  · have : tilePhysW T st i i = tileDiagU T st i + (msOf st).rho i := by
      rw [hU, sub_add_cancel]
      unfold tilePhysW TrialUpdates.physW
      rw [hAG]; simp [hk]
    rw [this]; exact (norm_add_le _ _).trans (by linarith)

/-- **Caps on every row at an unstopped prefix**, from the entry caps, the stopping rule on the
tested rows and the exponential tail on the others. The new constant is `C_e + 2 + C_ρ`. -/
theorem caps_prefix {K : RowConst} {C_e δ : ℝ} {b st : TileExecState P H T}
    (hCe : 0 ≤ C_e) (hstep : RowStep K (msOf b) (msOf st) (editS b) T.Q_test
      ((1 / 4 : ℝ) * T.t ^ Freedman.sPar) ((1 / 4 : ℝ) * T.Hscale * T.t ^ (Freedman.kPar / 4))
      δ ((1 / 4 : ℝ) * T.t ^ Freedman.sPar))
    (hδ : δ = T.t ^ (T.rExp - P.d_col / 2))
    (hL3 : 3 ≤ H.L) (hKt : K.t = T.t) (hN : (T.K_0.card : ℝ) ≤ K.N)
    (hbuf : ∀ i, i ∉ T.Q_test → ∀ z ∈ T.K_0, T.t ^ (-5 : ℝ) ≤ dR i z)
    (hKQ : T.K_0 ⊆ T.Q_test) (htail : TailSmall K T) (hent : EntryRows T C_e b)
    (hbm : MatCore b) (hm : MatCore st)
    (hdb : (msOf b).Decay K.g₀ K.g (2 * K.ν)) (hds : (msOf st).Decay K.g₀ K.g (2 * K.ν))
    (hCb : CoordOK K (msOf b)) (hCs : CoordOK K (msOf st)) :
    RowCaps T (C_e + 2 + K.C_ρ) st := by
  have ht := T.t_pos
  have ht1 := T.t_le_one
  have hd0 := P.hd_col_pos
  have hub := msOf_isUnit hbm
  have hus := msOf_isUnit hm
  have hsub : st.curSt.activeSet ⊆ b.curSt.activeSet := hstep.act_sub
  have hS : ∀ {i}, i ∉ T.Q_test → i ∉ editS b := fun hi h' =>
    hi (hKQ (Finset.mem_inter.mp h').1)
  have hta : 0 ≤ T.t ^ Freedman.aStarPar := Real.rpow_nonneg ht.le _
  have hts1 : T.t ^ Freedman.sPar ≤ 1 := Real.rpow_le_one ht.le ht1 (by unfold Freedman.sPar; norm_num)
  have htsa : T.t ^ Freedman.sPar ≤ T.t ^ Freedman.aStarPar :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
  have hts0 : 0 ≤ T.t ^ Freedman.sPar := Real.rpow_nonneg ht.le _
  have hta1 : T.t ^ Freedman.aStarPar ≤ 1 :=
    Real.rpow_le_one ht.le ht1 (by unfold Freedman.aStarPar Freedman.sPar; norm_num)
  have hH : 0 ≤ T.Hscale := Real.rpow_nonneg ht.le _
  have hM0 : 0 ≤ T.M0 := Real.rpow_nonneg ht.le _
  have hρ := K.hCρ
  have htl : ∀ {i}, i ∉ T.Q_test → expSum K.ν (editS b) i ≤ tailOf K T := fun hi =>
    expSum_tail hN hbuf hi
  have hUcap : ∀ i ∈ st.curSt.activeSet, ‖tileDiagU T st i‖ ≤ (C_e + 1) * T.t ^ Freedman.aStarPar := by
    intro i hi
    have he := hent.U i (hsub hi)
    by_cases hq : i ∈ T.Q_test
    · have h1 := hstep.lag i hq hi
      rw [msOf_U hm, msOf_U hbm] at h1
      linarith
    · have h1 := hstep.lag_remote hub hus hdb hCb hi (hS hq)
      rw [msOf_U hm, msOf_U hbm] at h1
      have h2 := (mul_le_mul_of_nonneg_left (htl hq) K.KU_nonneg).trans htail.U
      linarith
  have hWoff : ∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet, i ≠ j →
      wt i j * (msOf st).W i j ≤ C_e + 1 := by
    have hent' : ∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet, i ≠ j →
        wt i j * (msOf b).W i j ≤ C_e := fun i hi j hj hij => by
      rw [msOf_W hbm (hsub hi) (hsub hj) hij]; exact hent.W i (hsub hi) j (hsub hj) hij
    have hrem : ∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet, i ≠ j → i ∉ T.Q_test →
        wt i j * (msOf st).W i j ≤ C_e + 1 := fun i hi j hj hij hq => by
      have h1 := hstep.pair_remote hub hus hdb hCb hCs hi (hS hq) hj
      have h2 := (mul_le_mul_of_nonneg_left (htl hq) K.KW_nonneg).trans htail.W
      linarith [hent' i hi j hj hij]
    intro i hi j hj hij
    by_cases hqi : i ∈ T.Q_test
    · by_cases hqj : j ∈ T.Q_test
      · have h1 := hstep.pair i hqi j hqj hi hj hij
        linarith [hent' i hi j hj hij]
      · have h1 := hrem j hj i hi (Ne.symm hij) hqj
        rwa [MassState.W_symm hL3, show wt j i = wt i j by
          unfold wt; rw [linf_symm j i]] at h1
    · exact hrem i hi j hj hij hqi
  refine ⟨fun i hi j hj => ?_, fun i hi => ?_, fun i hi => ?_, fun i hq hi => ?_,
    fun i hi hq hx => ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [weight_self, one_mul]
      have h1 := physW_self_le hm hCs hi
      have h2 := hUcap i hi
      nlinarith
    · rw [← msOf_W hm hi hj hij]
      exact (hWoff i hi j hj hij).trans (by linarith)
  · refine (hUcap i hi).trans (mul_le_mul_of_nonneg_right (by linarith) hta)
  · have he := hent.H4 i (hsub hi)
    have h4 : (1 / 4 : ℝ) * T.Hscale * T.t ^ (Freedman.kPar / 4) ≤ T.Hscale := by
      have hk : T.t ^ (Freedman.kPar / 4) ≤ 1 := Real.rpow_le_one ht.le ht1
        (by unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num)
      have h5 := mul_le_mul_of_nonneg_left hk (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) hH)
      linarith
    have h6 : TrialUpdates.rowFourthSumH (tilePhysH T st) i ≤ (C_e + 1) * T.Hscale := by
      rw [← msOf_H4 hm hi]
      rw [← msOf_H4 hbm (hsub hi)] at he
      by_cases hq : i ∈ T.Q_test
      · linarith [hstep.fourth i hq hi]
      · have h1 := hstep.fourth_remote hKt.symm hub hus hdb hds hCs hi (hS hq)
        have h2 := (mul_le_mul_of_nonneg_left (htl hq) K.KH_nonneg).trans htail.H4
        linarith
    exact h6.trans (mul_le_mul_of_nonneg_right (by linarith) hH)
  · have h1 := hstep.defect i hq hi
    have he := hent.S_test i hq (hsub hi)
    rw [msOf_S2 hm hi, msOf_S2 hbm (hsub hi), hδ] at h1
    have h2 : T.t ^ (T.rExp - P.d_col / 2) ≤ T.t ^ (T.rExp - P.d_col) :=
      Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
    unfold TileConfig.Mcap
    linarith
  · have h1 := hstep.defect_remote hKt.symm hub hus hdb hds hCb hCs hi (hS hq)
    have he := hent.S_strip i (hsub hi) hq hx
    rw [msOf_S2 hm hi, msOf_S2 hbm (hsub hi)] at h1
    have h2 := (mul_le_mul_of_nonneg_left (htl hq) K.KS_nonneg).trans htail.S2
    have h3 : (C_e + 1) * T.M0 ≤ (C_e + 2 + K.C_ρ) * T.M0 :=
      mul_le_mul_of_nonneg_right (by linarith) hM0
    linarith

/-- **Exponential bound of the inverse at a prefix**, in the form of the prestate condition, from
the metric bound for the terminal set of the prefix. `c₁` is free of the clock. -/
theorem exp_tail {K : RowConst} {st : TileExecState P H T} {c₁ C_m C : ℝ} (hm : MatCore st)
    (hc₁ : 0 < c₁) (hKc : K.c = c₁ * T.t) (hKb : K.b = C_m * T.t ^ (-1.03 : ℝ))
    (hds : (msOf st).Decay K.g₀ K.g (2 * K.ν)) (hC1 : 2 / c₁ ≤ C) (hC2 : 24 / c₁ ≤ C)
    (hC3 : C_m ≤ C) :
    ∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet,
      ‖st.fullG i j‖ ≤ (C / T.t) * Real.exp (-(T.t / C) *
        max 0 ((ResetGeom.torusL1Dist H.L i j : ℝ) / 2 - C * T.t ^ (-1.03 : ℝ))) := by
  intro i hi j hj
  have ht := T.t_pos
  have hC : 0 < C := lt_of_lt_of_le (by positivity) hC1
  obtain ⟨h1, h2⟩ := hds i hi j hj
  rw [msOf_res hm] at h1 h2
  have hg : K.g₀ ≤ C / T.t := by
    unfold RowConst.g₀
    rw [hKc, ← div_div]
    exact div_le_div_of_nonneg_right hC1 ht.le
  set d : ℝ := (ResetGeom.torusL1Dist H.L i j : ℝ) with hd
  have hb : 0 ≤ T.t ^ (-1.03 : ℝ) := Real.rpow_nonneg ht.le _
  rcases le_total (d / 2 - C * T.t ^ (-1.03 : ℝ)) 0 with h0 | h0
  · rw [max_eq_left h0, mul_zero, Real.exp_zero, mul_one]
    exact h1.trans hg
  · rw [max_eq_right h0]
    refine h2.trans ?_
    unfold RowConst.g
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul hg (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
    have hν : 2 * K.ν = K.c / 48 := by unfold RowConst.ν; ring
    have hr : T.t / C ≤ K.c / 24 := by
      rw [hKc, div_le_div_iff₀ hC (by norm_num : (0 : ℝ) < 24)]
      have := (div_le_iff₀ hc₁).mp hC2
      nlinarith
    have hbK : K.b ≤ C * T.t ^ (-1.03 : ℝ) := by
      rw [hKb]; exact mul_le_mul_of_nonneg_right hC3 hb
    have h3 := mul_le_mul_of_nonneg_right hr h0
    have h4 := mul_le_mul_of_nonneg_left hbK (div_nonneg K.hc.le (by norm_num : (0 : ℝ) ≤ 24))
    rw [hν]
    linarith

end

end Anderson3D.OrdinaryTile.GapAPre
