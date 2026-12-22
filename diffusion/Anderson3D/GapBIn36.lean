import Anderson3D.GapBIn35
import Anderson3D.GapBIn28

/-!
# Part B: the far part of the energy records over all tiles of a sweep

* `far_tiles_sum`: for any list of tiles with bounded overlap, the far terms `farT` of all tiles are
  together at most `farTot` times the global split energy, without a factor of the volume.
* `runCfg`: the committed configuration at a position.
* `sweep_tile_far`: the far parts of the slot steps of tile `j` of `sweepSeq` are at most `farT`.  Only
  the site invariant at `j`, the soundness of the decision at `j` and the step path up to the end of
  tile `j` enter, so it also applies to a sweep which has been carried out up to some position only.
-/

namespace Anderson3D.GapBIn

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapALegalForm Anderson3D.GapA.Exec
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK
open AndersonTools TrialUpdates

noncomputable section

/-! ## 1. A list of tiles -/

section List

variable {L : ℕ} [NeZero L] {A₀ : Finset (Torus3D L)}

/-- Far term of one tile: weight constant `C`, rate `μ`, distance `R`; `Nk` bounds the size of the cascade
range and the number of steps. -/
def farT (C μ R Nk : ℝ) (K Q : Finset (Torus3D L)) (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ)
    (v : Torus3D L → ℂ) : ℝ := Nk * (farStepC C μ R Nk * farPhi μ K Q f v)

/-- Total of the far terms. -/
def farTot (C μ R Nk : ℝ) (M_ov D : ℕ) : ℝ :=
  Nk * (farStepC C μ R Nk * (farA1 μ Nk M_ov + farA2 μ Nk M_ov D))

lemma farA1_nn {μ Nk : ℝ} (hμ : 0 < μ) (hNk : 0 ≤ Nk) (M_ov : ℕ) : 0 ≤ farA1 μ Nk M_ov := by
  have := (Zsum_pos hμ).le
  unfold farA1; positivity

lemma farA2_nn {μ Nk : ℝ} (hμ : 0 < μ) (hNk : 0 ≤ Nk) (M_ov D : ℕ) : 0 ≤ farA2 μ Nk M_ov D := by
  have h1 := (Zsum_pos hμ).le
  have h2 := expB_nn hμ
  have h3 := ballB_nn D
  unfold farA2; positivity

lemma farTot_nn {C μ R Nk : ℝ} (hC : 0 ≤ C) (hμ : 0 < μ) (hNk : 0 ≤ Nk) (M_ov D : ℕ) :
    0 ≤ farTot C μ R Nk M_ov D :=
  mul_nonneg hNk (mul_nonneg (farStepC_nn hC hμ hNk)
    (add_nonneg (farA1_nn hμ hNk M_ov) (farA2_nn hμ hNk M_ov D)))

/-- **The far terms of all tiles**, in the form of `EnergySeq.TileForms.far`. -/
theorem far_tiles_sum {N M_ov D : ℕ} {C μ R Nk b : ℝ} (hC : 0 ≤ C) (hμ : 0 < μ) (hNk : 0 ≤ Nk)
    (hb : 0 < b) (hb1 : b ≤ 1) {Ka Qs : ℕ → Finset (Torus3D L)} (hsub : ∀ a < N, Ka a ⊆ Qs a)
    (hcard : ∀ a < N, ((Ka a).card : ℝ) ≤ Nk)
    (hov : ∀ x, ((Finset.range N).filter fun a => x ∈ Qs a).card ≤ M_ov)
    (hdiam : ∀ a < N, ∀ z ∈ Ka a, ∀ x ∈ Qs a, dR z x ≤ D)
    (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) (v : Torus3D L → ℂ) :
    ∑ a ∈ Finset.range N, farT C μ R Nk (Ka a) (Qs a) f v ≤
      farTot C μ R Nk M_ov D * splitE portSiteOf b Finset.univ Finset.univ f v := by
  have h1 := sum_farPhi_le hμ hNk hsub hcard hov hdiam f v
  have hA := farA1_nn hμ hNk M_ov
  have hB := farA2_nn hμ hNk M_ov D
  set S := ∑ p, ‖f p - v (portSiteOf p)‖ ^ 2 with hS
  set G := torusGradNormSq L v with hG
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : splitE portSiteOf b Finset.univ Finset.univ f v = S + b⁻¹ * G := rfl
  have hG1 : G ≤ b⁻¹ * G := le_mul_of_one_le_left hG0 ((one_le_inv₀ hb).2 hb1)
  have h2 : farA1 μ Nk M_ov * S + farA2 μ Nk M_ov D * G ≤
      (farA1 μ Nk M_ov + farA2 μ Nk M_ov D) * (S + b⁻¹ * G) := by
    have g1 := mul_le_mul_of_nonneg_left (show S ≤ S + b⁻¹ * G by linarith) hA
    have g2 := mul_le_mul_of_nonneg_left (show G ≤ S + b⁻¹ * G by linarith) hB
    rw [add_mul]; linarith
  unfold farT farTot
  rw [← Finset.mul_sum, ← Finset.mul_sum, e, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1.trans h2) (farStepC_nn hC hμ hNk)) hNk

end List

/-! ## 2. The committed tiles -/

section Sweep

variable {P : ScaleParams} {H : HorizonConfig P} {s : ℕ} {Ω : Type} {sch : SweepSchedule P H Ω s}
  {ω : Ω} {d : ∀ k, TileDecision sch k} {st0 : GlobalStageState H.L} {τ τ' hz : Torus3D H.L → Bool}
  {K : RowConst} {R : RunConst}

variable (sch d) in
/-- Committed configuration at position `j`. -/
def runCfg (j : ℕ) (hj : j < sch.order.length) : TileConfig P H s (sch.color sch.order[j]).val :=
  if (d sch.order[j]).accept then sch.cfg sch.order[j] else sch.retryCfg sch.order[j]

lemma runCfg_K0 (j : ℕ) (hj : j < sch.order.length) : (runCfg sch d j hj).K_0 = runK0 sch d j := by
  unfold runCfg runK0; rw [dite_eq_left hj]; split_ifs <;> rfl

lemma runCfg_Q0 (j : ℕ) (hj : j < sch.order.length) : (runCfg sch d j hj).Q_0 = runQ0 sch d j := by
  unfold runCfg runQ0; rw [dite_eq_left hj]; split_ifs <;> rfl

/-- **The committed trial at position `j`**: its caps, its comparison weights and its place in
`sweepSeq`. -/
theorem sweep_tile_trial {R₀ Rv η ρ₁ H_in C_in ηp εp : ℝ} {M_ov Rd n : ℕ} (hρ : ρ₁ < 1)
    (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' hz)
    (hA : 1 ≤ sch.A_pass) (hA0 : 0 ≤ sch.A_pass) (hg : max R.g (R.W₀ / R.m) ≤ sch.A_pass)
    (hcs : CoordSmall P H η) (hrm : SweepRoomSmall P H R₀ Rv) (h0 : StageSites P H s R₀ η st0)
    (hF : ∀ k, TrialFits K R (sch.cfg k) sch.A_pass Rv η)
    (hF' : ∀ k, TrialFits K R (sch.retryCfg k) sch.A_pass Rv η)
    (hI : RunInputs sch ω d st0 K R M_ov Rd H_in C_in)
    (j : ℕ) (hj : j < sch.order.length)
    (hSw : SwInv sch st0 τ τ' hz j (prefixAccM sch ω d st0 j))
    (hre : (d sch.order[j]).accept = false → (d sch.order[j]).retry ≠ none)
    (hS : GapLoc.TileSound sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j]))
    (hn : sweepBd sch d (j + 1) ≤ n)
    (hP : StepPath st0.activeSet n (sweepSeq sch ω d st0) ηp εp) :
    sweepBd sch d (j + 1) = sweepBd sch d j + ((runCfg sch d j hj).numSlots + 1) ∧
    ∃ (st1 : GlobalStageState H.L) (mass1 : Torus3D H.L → ℝ) (σ₁ : Torus3D H.L → Bool)
      (ωT : TileOmega P H (runCfg sch d j hj)) (base : Torus3D H.L → ℂ),
      TrialCaps (farK K sch.A_pass hA0 ρ₁ hρ) (runCfg sch d j hj) st1 mass1 σ₁ sch.A_pass ωT base
        (runCfg sch d j hj).numSlots ∧ st1.activeSet ⊆ st0.activeSet ∧
      (∀ k ≤ (runCfg sch d j hj).numSlots,
        ∀ i ∈ (ofExec _ (runTileFreeM (runCfg sch d j hj) st1 mass1 σ₁ sch.A_pass k ωT)).act,
          0 ≤ massP (ofExec _ (runTileFreeM (runCfg sch d j hj) st1 mass1 σ₁ sch.A_pass k ωT)) i ∧
          massP (ofExec _ (runTileFreeM (runCfg sch d j hj) st1 mass1 σ₁ sch.A_pass k ωT)) i ≤ pCap P) ∧
      ∀ m ≤ (runCfg sch d j hj).numSlots, sweepSeq sch ω d st0 (sweepBd sch d j + (m + 1)) =
        ofExec _ (runTileFreeM (runCfg sch d j hj) st1 mass1 σ₁ sch.A_pass m ωT) := by
  have hL3 : 3 ≤ H.L := by have := hI.hL; omega
  have hE := hI.entry_all j hj.le
  have hsl : ∀ v ∈ (sch.cfg sch.order[j]).slotList, TodoAt sch j v := fun v hv =>
    (todoAt_slot hV hj (List.mem_toFinset.mpr hv)).1
  have hES := entrySites_of_swInv (sch.cfg sch.order[j]) sch hcs (hF _).conv2 hrm h0 hT.entry hSw hsl
    (sch.signOf (prefixAccM sch ω d st0 j).st) (fun v => hT.sign_rule _ v)
  have htwo : ∀ v ∈ (prefixAccM sch ω d st0 j).st.activeSet,
      (prefixAccM sch ω d st0 j).mass v = 1 ∨ (prefixAccM sch ω d st0 j).mass v = P.q := fun v hv =>
    ((hSw v).mass_cases (by simpa [GlobalStageState.activeSet] using hv)).imp And.right And.right
  have hseq := fun i hi => sweepSeq_in (ω := ω) (st0 := st0) (d := d) j hj i hi
  have hlen : sweepBd sch d (j + 1) = sweepBd sch d j + tileLen sch sch.order[j] (d sch.order[j]) := by
    unfold sweepBd; rw [glueBd_succ]; unfold sweepLen; rw [dite_eq_left hj]
  -- the survivors of the whole run are active during the tile
  have hP1 : StepPath st0.activeSet (sweepBd sch d (j + 1)) (sweepSeq sch ω d st0) ηp εp :=
    { hP with
      t_eq := fun k hk => hP.t_eq k (hk.trans_le hn)
      site := fun k hk => hP.site k (hk.trans_le hn) }
  have hend : (sweepRunM sch ω d st0).st.activeSet ⊆
      (sweepSeq sch ω d st0 (sweepBd sch d (j + 1))).act := by
    rw [sweepSeq_bd _ hj]
    have h1 := runM_act_anti (ω := ω) (d := d) (st0 := st0) (show j + 1 ≤ sch.order.length from hj) le_rfl
    have h2 : (runM sch ω d st0 sch.order.length).act = (sweepRunM sch ω d st0).st.activeSet := by
      unfold runM accM; rw [prefixAccM_length, ofAcc_act]
    rwa [h2] at h1
  have hactj : (prefixAccM sch ω d st0 j).st.activeSet ⊆ st0.activeSet := by
    have h1 := runM_act_anti (ω := ω) (d := d) (st0 := st0) (Nat.zero_le j) hj.le
    rw [hI.matches_in.act_eq] at h1
    unfold runM accM at h1; rwa [ofAcc_act] at h1
  have hC0 : 0 ≤ P.C_A + 2 := by linarith [C_A_pos P]
  unfold runCfg
  cases ha : (d sch.order[j]).accept with
  | true =>
    have hl : tileLen sch sch.order[j] (d sch.order[j]) = (sch.cfg sch.order[j]).numSlots + 1 := by
      unfold tileLen; rw [ha]; rfl
    have hts : tileSeq sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j]) =
        trialSeq (sch.cfg sch.order[j]) (prefixAccM sch ω d st0 j).st (prefixAccM sch ω d st0 j).mass
          (sch.signOf (prefixAccM sch ω d st0 j).st) sch.A_pass (sch.seed sch.order[j] ω)
          (accM sch (prefixAccM sch ω d st0 j)) := by unfold tileSeq; rw [ha]; rfl
    have hMs : ∀ i ≤ (sch.cfg sch.order[j]).numSlots, sweepSeq sch ω d st0 (sweepBd sch d j + (i + 1)) =
        ofExec (sch.cfg sch.order[j]) (runTileFreeM (sch.cfg sch.order[j]) (prefixAccM sch ω d st0 j).st
          (prefixAccM sch ω d st0 j).mass (sch.signOf (prefixAccM sch ω d st0 j).st) sch.A_pass i
          (sch.seed sch.order[j] ω)) := fun i hi => by
      rw [hseq (i + 1) (by omega), hts]; rfl
    have hT' : ∀ i ≤ (sch.cfg sch.order[j]).numSlots, (runTileFreeM (sch.cfg sch.order[j])
        (prefixAccM sch ω d st0 j).st (prefixAccM sch ω d st0 j).mass
        (sch.signOf (prefixAccM sch ω d st0 j).st) sch.A_pass i
        (sch.seed sch.order[j] ω)).curSt.activeSetᶜ ⊆ (sweepRunM sch ω d st0).st.activeSetᶜ :=
      fun i hi => by
        refine Finset.compl_subset_compl.2 ?_
        have h1 := hend.trans (sweepSeq_act_end hP1 (k := sweepBd sch d j + (i + 1)) (by omega))
        rw [hMs i hi, show (ofExec (sch.cfg sch.order[j]) _).act = _ from ofAcc_act _ _ _] at h1
        exact h1
    have hcap := trialCaps_of_outer hρ hL3 hI.hL hA hg hcs (hF _) hE hES (hS.accept_outer ha) htwo hT'
      hI.metric
    exact ⟨by rw [hlen, hl]; rfl, _, _, _, _, _, hcap, hactj,
      fun k hk => trial_massP hC0 hcs (hF _).conv hES hcap hk, hMs⟩
  | false =>
    obtain ⟨ω', hr⟩ := Option.ne_none_iff_exists'.1 (hre ha)
    have hl : tileLen sch sch.order[j] (d sch.order[j]) = (sch.retryCfg sch.order[j]).numSlots + 1 := by
      unfold tileLen; rw [ha, hr]; rfl
    have hts : tileSeq sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j]) =
        trialSeq (sch.retryCfg sch.order[j]) (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j])
          (prefixAccM sch ω d st0 j).mass
          (sch.signOf (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j])) sch.A_pass ω'
          (accM sch (prefixAccM sch ω d st0 j)) := by unfold tileSeq; rw [ha, hr]; rfl
    have hroll : (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j]).activeSet =
        (prefixAccM sch ω d st0 j).st.activeSet := markPending_active _ _
    have hMs : ∀ i ≤ (sch.retryCfg sch.order[j]).numSlots,
        sweepSeq sch ω d st0 (sweepBd sch d j + (i + 1)) =
        ofExec (sch.retryCfg sch.order[j]) (runTileFreeM (sch.retryCfg sch.order[j])
          (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j]) (prefixAccM sch ω d st0 j).mass
          (sch.signOf (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j])) sch.A_pass i ω') :=
      fun i hi => by rw [hseq (i + 1) (by omega), hts]; rfl
    have hES' : EntrySites (sch.retryCfg sch.order[j]) Rv η (P.C_A + 2)
        (sch.signOf (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j]))
        (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j]) (prefixAccM sch ω d st0 j).mass := by
      refine entrySites_retry hES _ (fun v => hT.sign_rule _ v) (fun v => hT.sign_rule _ v)
        fun v hv => ?_
      have h1 : v ∈ (sch.retryCfg sch.order[j]).Q_tile := List.mem_toFinset.mpr hv
      rw [hV.retry_slots] at h1
      exact List.mem_toFinset.mp h1
    have hT' : ∀ i ≤ (sch.retryCfg sch.order[j]).numSlots, (runTileFreeM (sch.retryCfg sch.order[j])
        (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j]) (prefixAccM sch ω d st0 j).mass
        (sch.signOf (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j])) sch.A_pass i
        ω').curSt.activeSetᶜ ⊆ (sweepRunM sch ω d st0).st.activeSetᶜ := fun i hi => by
      refine Finset.compl_subset_compl.2 ?_
      have h1 := hend.trans (sweepSeq_act_end hP1 (k := sweepBd sch d j + (i + 1)) (by omega))
      rw [hMs i hi, show (ofExec (sch.retryCfg sch.order[j]) _).act = _ from ofAcc_act _ _ _] at h1
      exact h1
    have hcap := trialCaps_of_outer hρ hL3 hI.hL hA hg hcs (hF' _) (hE.markPending _) hES'
      (hS.retry_outer ha ω' hr) (fun v hv => htwo v (hroll ▸ hv)) hT' hI.metric
    exact ⟨by rw [hlen, hl]; rfl, _, _, _, _, _, hcap, hroll.le.trans hactj,
      fun k hk => trial_massP hC0 hcs (hF' _).conv hES' hcap hk, hMs⟩

/-- Constant of the far terms of the run. -/
def runWC (P : ScaleParams) (K : RowConst) (A_pass : ℝ) (hA : 0 ≤ A_pass) (ρ₁ : ℝ) (hρ : ρ₁ < 1) : ℝ :=
  wtC (farK K A_pass hA ρ₁ hρ).κ (pCap P)

lemma runWC_nn (P : ScaleParams) (K : RowConst) (A_pass : ℝ) (hA : 0 ≤ A_pass) (ρ₁ : ℝ) (hρ : ρ₁ < 1) :
    0 ≤ runWC P K A_pass hA ρ₁ hρ := wtC_nn _ _

/-- **Far part of a trial at a prefix, in the form of `farT`** (`hfar` of `GapAJoin.trial_energy`). -/
theorem trial_far_le {l : ℕ} {T : TileConfig P H s l} {A₀ : Finset (Torus3D H.L)} {A_pass ρ₁ : ℝ}
    {hA0 : 0 ≤ A_pass} {hρ : ρ₁ < 1} {st1 : GlobalStageState H.L} {mass1 : Torus3D H.L → ℝ}
    {σ₁ : Torus3D H.L → Bool} {ωT : TileOmega P H T} {base : Torus3D H.L → ℂ} {kM k : ℕ}
    (h : TrialCaps (farK K A_pass hA0 ρ₁ hρ) T st1 mass1 σ₁ A_pass ωT base kM) (hKQ : T.K_0 ⊆ T.Q_0)
    (hk : k ≤ kM)
    (hP : ∀ j ≤ k, ∀ i ∈ (ofExec T (runTileFreeM T st1 mass1 σ₁ A_pass j ωT)).act,
      0 ≤ massP (ofExec T (runTileFreeM T st1 mass1 σ₁ A_pass j ωT)) i ∧
        massP (ofExec T (runTileFreeM T st1 mass1 σ₁ A_pass j ωT)) i ≤ pCap P)
    (hcard : (T.K_0.card : ℝ) ≤ K.N) {Rq : ℝ} (hR : ∀ x, x ∉ T.Q_0 → ∀ z ∈ T.K_0, Rq ≤ dR x z)
    {b : ℕ} {Ms : ℕ → MassState H.L}
    (hMs : ∀ m ≤ k, Ms (b + (m + 1)) = ofExec T (runTileFreeM T st1 mass1 σ₁ A_pass m ωT))
    (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) (v : Torus3D H.L → ℂ) :
    ∃ z : ℂ, ∑ m ∈ Finset.range k,
      (|stepFar (P := P) A₀ T (Ms (b + (m + 1))) (Ms (b + (m + 1 + 1))) f| +
        crossE (boxQ A₀ T) (stepDel A₀ (Ms (b + (m + 1))) (Ms (b + (m + 1 + 1))))
          (portWt (P := P) A₀ (Ms (b + (m + 1)))) (portAlive A₀ (Ms (b + (m + 1 + 1)))) f z) ≤
      farT (runWC P K A_pass hA0 ρ₁ hρ) K.ν Rq K.N T.K_0 T.Q_0 f v := by
  have hν : (farK K A_pass hA0 ρ₁ hρ).ν = 2 * K.ν := by
    change K.c / 48 = 2 * (K.c / 96); ring
  have hC := runWC_nn P K A_pass hA0 ρ₁ hρ
  have h0 := mul_nonneg (farStepC_nn (R := Rq) hC K.ν_pos K.hN) (farPhi_nn K.ν T.K_0 T.Q_0 f v)
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    refine ⟨0, ?_⟩
    rw [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg K.hN h0
  · have hcs : 0 < T.K_0.card :=
      hkpos.trans_le ((hk.trans h.le).trans (numSlots_le_card T))
    obtain ⟨z₀, hz⟩ := Finset.card_pos.1 hcs
    refine ⟨v z₀, (trial_far_sum h hKQ hk hP K.ν_pos hν hcard hR hMs hz f v).trans ?_⟩
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hcard) h0
    exact_mod_cast (hk.trans h.le).trans (numSlots_le_card T)

/-- **Far part of tile `j` of the real sequence.** -/
theorem sweep_tile_far {A₀ : Finset (Torus3D H.L)} {R₀ Rv η ρ₁ H_in C_in ηp εp Rq : ℝ} {M_ov Rd n : ℕ}
    (hρ : ρ₁ < 1) (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' hz)
    (hA : 1 ≤ sch.A_pass) (hA0 : 0 ≤ sch.A_pass) (hg : max R.g (R.W₀ / R.m) ≤ sch.A_pass)
    (hcs : CoordSmall P H η) (hrm : SweepRoomSmall P H R₀ Rv) (h0 : StageSites P H s R₀ η st0)
    (hF : ∀ k, TrialFits K R (sch.cfg k) sch.A_pass Rv η)
    (hF' : ∀ k, TrialFits K R (sch.retryCfg k) sch.A_pass Rv η)
    (hI : RunInputs sch ω d st0 K R M_ov Rd H_in C_in)
    (j : ℕ) (hj : j < sch.order.length)
    (hSw : SwInv sch st0 τ τ' hz j (prefixAccM sch ω d st0 j))
    (hre : (d sch.order[j]).accept = false → (d sch.order[j]).retry ≠ none)
    (hS : GapLoc.TileSound sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j]))
    (hn : sweepBd sch d (j + 1) ≤ n)
    (hP : StepPath st0.activeSet n (sweepSeq sch ω d st0) ηp εp)
    (hsub : runK0 sch d j ⊆ runQ0 sch d j)
    (hRq : ∀ x, x ∉ runQ0 sch d j → ∀ z ∈ runK0 sch d j, Rq ≤ dR x z)
    {k : ℕ} (hk : k ≤ (runCfg sch d j hj).numSlots)
    (f : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) (v : Torus3D H.L → ℂ) :
    ∃ z : ℂ, ∑ m ∈ Finset.range k,
      (|stepFar (P := P) A₀ (runCfg sch d j hj) (sweepSeq sch ω d st0 (sweepBd sch d j + (m + 1)))
          (sweepSeq sch ω d st0 (sweepBd sch d j + (m + 1 + 1))) f| +
        crossE (boxQ A₀ (runCfg sch d j hj))
          (stepDel A₀ (sweepSeq sch ω d st0 (sweepBd sch d j + (m + 1)))
            (sweepSeq sch ω d st0 (sweepBd sch d j + (m + 1 + 1))))
          (portWt (P := P) A₀ (sweepSeq sch ω d st0 (sweepBd sch d j + (m + 1))))
          (portAlive A₀ (sweepSeq sch ω d st0 (sweepBd sch d j + (m + 1 + 1)))) f z) ≤
      farT (runWC P K sch.A_pass hA0 ρ₁ hρ) K.ν Rq K.N (runK0 sch d j) (runQ0 sch d j) f v := by
  obtain ⟨-, st1, mass1, σ₁, ωT, base, hcap, -, hm, hMs⟩ := sweep_tile_trial hρ hV hT hA hA0 hg hcs hrm
    h0 hF hF' hI j hj hSw hre hS hn hP
  rw [← runCfg_K0 j hj, ← runCfg_Q0 j hj] at hsub hRq ⊢
  refine trial_far_le hcap hsub hk (fun i hi => hm i (hi.trans hk)) ?_ hRq
    (fun m hmk => hMs m (hmk.trans hk)) f v
  rw [runCfg_K0]
  exact runK0_card (fun k => (hF k).card) (fun k => (hF' k).card) j

end Sweep

end

end Anderson3D.GapBIn
