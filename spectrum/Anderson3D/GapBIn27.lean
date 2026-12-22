import Anderson3D.GapALegalFormCaps
import Anderson3D.GapALegalFormFarSum
import Anderson3D.GapALegalFormCond
import Anderson3D.GapALegalFormRun
import Anderson3D.GapAJoinStage

/-!
# Part B: the kernel records of one committed tile

* `trial_farF`: at every prefix of a committed trial the record of the kernel is a local part on `Q_0`
  of norm `ε_J` plus an entrywise far part `farF`, given the shifted cap of the earlier kernels.
* `runK0`, `runQ0`: cascade range and outer box of the committed configuration at each position.
* `sweep_tile_split`: the same for tile `j` of the real sequence `sweepSeq`.
-/

namespace Anderson3D.GapBIn

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapALegalForm Anderson3D.GapA.Exec
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK
open AndersonTools TrialUpdates

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Size of the local part of the kernel record of a tile at the clock `t`. -/
def kerε (K : RowConst) (R : RunConst) (t : ℝ) : ℝ :=
  2 * convD K R + 2 * (2 * t ^ (Freedman.aStarPar / 2))

/-- Constant of the far part of the kernel record of a tile. -/
def kerC (K : RowConst) (A_pass : ℝ) (hA : 0 ≤ A_pass) (ρ₁ : ℝ) (hρ : ρ₁ < 1) : ℝ :=
  K.N * (farK K A_pass hA ρ₁ hρ).cF

lemma kerC_nn (K : RowConst) (A_pass : ℝ) (hA : 0 ≤ A_pass) (ρ₁ : ℝ) (hρ : ρ₁ < 1) :
    0 ≤ kerC K A_pass hA ρ₁ hρ := mul_nonneg K.hN (FarConst.cF_nn _)

lemma convD_nn (K : RowConst) (R : RunConst) (hg : 0 ≤ R.g) : 0 ≤ convD K R := by
  have h1 := K.ht; have h2 := K.hMA; have h3 := K.hCρ; have h4 := R.m_pos
  unfold convD; positivity

lemma kerε_nn (K : RowConst) (R : RunConst) (hg : 0 ≤ R.g) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ kerε K R t := by
  have h1 := convD_nn K R hg
  have h2 := Real.rpow_nonneg ht (Freedman.aStarPar / 2)
  unfold kerε; linarith

lemma numSlots_le_card (T : TileConfig P H s l) : T.numSlots ≤ T.K_0.card := by
  have h1 : T.slotList.toFinset.card = T.numSlots := List.toFinset_card_of_nodup T.hslots_nodup
  rw [← h1]; exact Finset.card_le_card T.hslots_sub_K0

variable {T : TileConfig P H s l} {K : RowConst} {R : RunConst} {st0 : GlobalStageState H.L}
  {mass0 : Torus3D H.L → ℝ} {σ₀ : Torus3D H.L → Bool} {A_pass : ℝ} {ω : TileOmega P H T}

/-- **Kernel record of one committed trial at every prefix.** `Ms b` is the state before the tile. -/
theorem trial_farF {Rv η ρ₁ : ℝ} (hρ : ρ₁ < 1) (hL : 3 ≤ H.L)
    (hLb : 4 * (Nat.ceil (2 * K.b) + 2) + 2 < H.L) (hA : 1 ≤ A_pass) (hA0 : 0 ≤ A_pass) (hg0 : 0 ≤ R.g)
    (hg : max R.g (R.W₀ / R.m) ≤ A_pass) (hcs : CoordSmall P H η) (hF : TrialFits K R T A_pass Rv η)
    (hE : EntryOK K R T.t st0 mass0) (hS : EntrySites T Rv η (P.C_A + 2) σ₀ st0 mass0)
    (hout : GapLoc.OuterBound T A_pass fun k => runTileFreeM T st0 mass0 σ₀ A_pass k ω)
    (htwo : ∀ v ∈ st0.activeSet, mass0 v = 1 ∨ mass0 v = P.q) {T' : Finset (Torus3D H.L)}
    (hT' : ∀ k ≤ T.numSlots, (runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.activeSetᶜ ⊆ T')
    (hmetric : ∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 - K.b ≤
      ResetGeom.collapsedDist H.L T' x y)
    {A₀ : Finset (Torus3D H.L)} (hact : st0.activeSet ⊆ A₀) {n b : ℕ} {Ms : ℕ → MassState H.L}
    (hB : (ofAcc T.t st0 mass0).Same (Ms b))
    (hMs : ∀ m ≤ T.numSlots, Ms (b + (m + 1)) = ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass m ω))
    {j : ℕ} (hj : j ≤ T.numSlots + 1)
    (hball : ∀ m < j, Ball (portK A₀ P.w P.q (Ms (b + m))) ρ₁) :
    ∃ Jl Jf : Matrix ({i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ({i // i ∈ A₀} ⊕ {i // i ∈ A₀}) ℂ,
      (portPhase A₀ P.w P.q n Ms).errFrom b j = Jl + Jf ∧
      (∀ p p', Jl p p' ≠ 0 → portSiteOf p ∈ T.Q_0 ∧ portSiteOf p' ∈ T.Q_0) ∧
      Traces.OpNormLe Jl (kerε K R T.t) ∧
      ∀ p p', ‖Jf p p'‖ ≤ if portSiteOf p ∈ T.Q_0 ∧ portSiteOf p' ∈ T.Q_0 then 0 else
        kerC K A_pass hA0 ρ₁ hρ *
          (expSum (2 * K.ν) T.K_0 (portSiteOf p) * expSum (2 * K.ν) T.K_0 (portSiteOf p')) := by
  have hcap := trialCaps_of_outer hρ hL hLb hA hg hcs hF hE hS hout htwo hT' hmetric
  have ht0 : 0 ≤ T.t ^ (Freedman.aStarPar / 2) := Real.rpow_nonneg T.t_pos.le _
  have hc0 := hMs 0 (Nat.zero_le _)
  have hconv : ConvStep T.Q_0 (convD K R) (Ms b) (Ms (b + 1)) := by
    have h1 := convStep_of_entry (ω := ω) (A_pass := A_pass) (σ₀ := σ₀) hE hcap.slot_one
      (fun i hi => (hcap.coord 0 (Nat.zero_le _) i (by
        rw [show (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)).act =
          (initTileExecStateM T st0 mass0 σ₀).curSt.activeSet from ofAcc_act _ _ _, init_act]
        exact hi)).1) hB
    rw [← hc0] at h1
    exact h1
  have hrec : ∀ k ≤ T.numSlots, Traces.OpNormLe (runTileFreeM T st0 mass0 σ₀ A_pass k ω).recJ
      (2 * T.t ^ (Freedman.aStarPar / 2)) := fun k hk =>
    (opNormLe_iff_l2_opNorm_le _ (by positivity)).2 (hout.records k hk).J
  obtain ⟨Jl, Jf, h1, h2, h3, h4⟩ := trial_split hcap (n := n) hMs hact
    (hF.test.trans T.htest_sub_Q0) (convD_nn K R hg0) (by positivity) hconv hrec hj hball
  refine ⟨Jl, Jf, h1, h2, h3, fun p p' => (h4 p p').trans ?_⟩
  have hν : (farK K A_pass (by linarith) ρ₁ hρ).ν = 2 * K.ν := by
    change K.c / 48 = 2 * (K.c / 96); ring
  split_ifs with hpp
  · exact le_rfl
  · rw [hν]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (expSum_nonneg _ _ _) (expSum_nonneg _ _ _))
    refine mul_le_mul_of_nonneg_right ?_ (FarConst.cF_nn _)
    exact le_trans (by exact_mod_cast numSlots_le_card T) hF.card

/-! ## The committed configurations along the run -/

section Sweep

variable {Ω : Type} (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k)

/-- Cascade range of the committed configuration at position `j`. -/
def runK0 (j : ℕ) : Finset (Torus3D H.L) :=
  if h : j < sch.order.length then
    if (d sch.order[j]).accept then (sch.cfg sch.order[j]).K_0 else (sch.retryCfg sch.order[j]).K_0
  else ∅

/-- Outer box of the committed configuration at position `j`. -/
def runQ0 (j : ℕ) : Finset (Torus3D H.L) :=
  if h : j < sch.order.length then
    if (d sch.order[j]).accept then (sch.cfg sch.order[j]).Q_0 else (sch.retryCfg sch.order[j]).Q_0
  else ∅

variable {sch ω d} {st0 : GlobalStageState H.L} {τ τ' hz : Torus3D H.L → Bool}

lemma runK0_card (hF : ∀ k, ((sch.cfg k).K_0.card : ℝ) ≤ K.N)
    (hF' : ∀ k, ((sch.retryCfg k).K_0.card : ℝ) ≤ K.N) (j : ℕ) : ((runK0 sch d j).card : ℝ) ≤ K.N := by
  unfold runK0
  split_ifs
  · exact hF _
  · exact hF' _
  · simpa using K.hN

/-- The survivors after the sweep are active at every step of the real sequence. -/
lemma sweepSeq_act_end {η ε : ℝ} {n : ℕ} {A₀ : Finset (Torus3D H.L)} {Ms : ℕ → MassState H.L}
    (h : StepPath A₀ n Ms η ε) {k : ℕ} (hk : k ≤ n) : (Ms n).act ⊆ (Ms k).act := by
  induction n, hk using Nat.le_induction with
  | base => exact subset_rfl
  | succ m hkm ih =>
    refine (h.massPath.act_anti m (Nat.lt_succ_self m)).trans (ih ?_)
    exact { h with
      t_eq := fun k hk => h.t_eq k (Nat.lt_succ_of_lt hk)
      site := fun k hk => h.site k (Nat.lt_succ_of_lt hk) }

/-- **Tile `j` of the real sequence**: the split of the kernel record at every prefix, given the
shifted cap at the earlier steps of the tile. -/
theorem sweep_tile_split {R₀ Rv η ρ₁ H_in C_in : ℝ} {M_ov Rd : ℕ} {c : SiteConst} (hρ : ρ₁ < 1)
    (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' hz)
    (hC : TrialsCommitted sch ω d st0) (hA : 1 ≤ sch.A_pass) (hA0 : 0 ≤ sch.A_pass) (hg0 : 0 ≤ R.g)
    (hg : max R.g (R.W₀ / R.m) ≤ sch.A_pass)
    (hcs : CoordSmall P H η) (hrm : SweepRoomSmall P H R₀ Rv) (h0 : StageSites P H s R₀ η st0)
    (hF : ∀ k, TrialFits K R (sch.cfg k) sch.A_pass Rv η)
    (hF' : ∀ k, TrialFits K R (sch.retryCfg k) sch.A_pass Rv η)
    (hS : ∀ j (hj : j < sch.order.length),
      GapLoc.TileSound sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j]))
    (hI : RunInputs sch ω d st0 K R M_ov Rd H_in C_in)
    (hP : StepPath st0.activeSet (sweepN sch d) (sweepSeq sch ω d st0) (c.ηc (H.clock s)) c.εc)
    (j : ℕ) (hj : j < sch.order.length) (m : ℕ) (hm : m ≤ sweepBd sch d (j + 1) - sweepBd sch d j)
    (hball : ∀ i < m, Ball ((portPhase st0.activeSet P.w P.q (sweepN sch d)
      (sweepSeq sch ω d st0)).K (sweepBd sch d j + i)) ρ₁) :
    ∃ Jl Jf : Matrix ({i // i ∈ st0.activeSet} ⊕ {i // i ∈ st0.activeSet})
        ({i // i ∈ st0.activeSet} ⊕ {i // i ∈ st0.activeSet}) ℂ,
      (portPhase st0.activeSet P.w P.q (sweepN sch d) (sweepSeq sch ω d st0)).errFrom
        (sweepBd sch d j) m = Jl + Jf ∧
      (∀ p p', Jl p p' ≠ 0 → portSiteOf p ∈ runQ0 sch d j ∧ portSiteOf p' ∈ runQ0 sch d j) ∧
      Traces.OpNormLe Jl (kerε K R (H.clock s)) ∧
      ∀ p p', ‖Jf p p'‖ ≤ farF (kerC K sch.A_pass hA0 ρ₁ hρ) (2 * K.ν) (runK0 sch d) (runQ0 sch d) j p p' := by
  have hL3 : 3 ≤ H.L := by have := hI.hL; omega
  have hE := hI.entry_all j hj.le
  have hSw := swInv_prefixAccM sch ω d st0 τ τ' hz hV hT hC j hj.le
  have hsl : ∀ v ∈ (sch.cfg sch.order[j]).slotList, TodoAt sch j v := fun v hv =>
    (todoAt_slot hV hj (List.mem_toFinset.mpr hv)).1
  have hES := entrySites_of_swInv (sch.cfg sch.order[j]) sch hcs (hF _).conv2 hrm h0 hT.entry hSw hsl
    (sch.signOf (prefixAccM sch ω d st0 j).st) (fun v => hT.sign_rule _ v)
  have htwo : ∀ v ∈ (prefixAccM sch ω d st0 j).st.activeSet,
      (prefixAccM sch ω d st0 j).mass v = 1 ∨ (prefixAccM sch ω d st0 j).mass v = P.q := fun v hv =>
    (prefixAccM_mass sch ω d st0 τ τ' hz hV hT hC j hj.le v hv).imp And.right And.right
  have hseq := fun i hi => sweepSeq_in (ω := ω) (st0 := st0) (d := d) j hj i hi
  have hlen : sweepBd sch d (j + 1) = sweepBd sch d j + tileLen sch sch.order[j] (d sch.order[j]) := by
    unfold sweepBd; rw [glueBd_succ]; unfold sweepLen; rw [dite_eq_left hj]
  have hle : sweepBd sch d (j + 1) ≤ sweepN sch d := sweepBd_mono hj
  have hend : (sweepSeq sch ω d st0 (sweepN sch d)).act = (sweepRunM sch ω d st0).st.activeSet := by
    unfold sweepN; rw [sweepSeq_bd _ le_rfl]; unfold runM accM; rw [prefixAccM_length, ofAcc_act]
  have hactj : (prefixAccM sch ω d st0 j).st.activeSet ⊆ st0.activeSet := by
    have h1 := runM_act_anti (ω := ω) (d := d) (st0 := st0) (Nat.zero_le j) hj.le
    rw [hI.matches_in.act_eq] at h1
    unfold runM accM at h1; rwa [ofAcc_act] at h1
  have hbm : m ≤ tileLen sch sch.order[j] (d sch.order[j]) := by omega
  cases ha : (d sch.order[j]).accept with
  | true =>
    have hl : tileLen sch sch.order[j] (d sch.order[j]) = (sch.cfg sch.order[j]).numSlots + 1 := by
      unfold tileLen; rw [ha]; rfl
    have hts : tileSeq sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j]) =
        trialSeq (sch.cfg sch.order[j]) (prefixAccM sch ω d st0 j).st (prefixAccM sch ω d st0 j).mass
          (sch.signOf (prefixAccM sch ω d st0 j).st) sch.A_pass (sch.seed sch.order[j] ω)
          (accM sch (prefixAccM sch ω d st0 j)) := by unfold tileSeq; rw [ha]; rfl
    have hQ : runQ0 sch d j = (sch.cfg sch.order[j]).Q_0 := by
      unfold runQ0; rw [dite_eq_left hj, ite_eq_left ha]
    have hK : runK0 sch d j = (sch.cfg sch.order[j]).K_0 := by
      unfold runK0; rw [dite_eq_left hj, ite_eq_left ha]
    have hMs : ∀ i ≤ (sch.cfg sch.order[j]).numSlots, sweepSeq sch ω d st0 (sweepBd sch d j + (i + 1)) =
        ofExec (sch.cfg sch.order[j]) (runTileFreeM (sch.cfg sch.order[j]) (prefixAccM sch ω d st0 j).st
          (prefixAccM sch ω d st0 j).mass (sch.signOf (prefixAccM sch ω d st0 j).st) sch.A_pass i
          (sch.seed sch.order[j] ω)) := fun i hi => by
      rw [hseq (i + 1) (by omega), hts]; rfl
    have hB : (ofAcc (sch.cfg sch.order[j]).t (prefixAccM sch ω d st0 j).st
        (prefixAccM sch ω d st0 j).mass).Same (sweepSeq sch ω d st0 (sweepBd sch d j)) := by
      rw [sweepSeq_bd j hj.le]
      exact ⟨rfl, rfl, fun i => MassState.CoreEq.refl _, fun i => rfl⟩
    have hT' : ∀ i ≤ (sch.cfg sch.order[j]).numSlots, (runTileFreeM (sch.cfg sch.order[j])
        (prefixAccM sch ω d st0 j).st (prefixAccM sch ω d st0 j).mass
        (sch.signOf (prefixAccM sch ω d st0 j).st) sch.A_pass i
        (sch.seed sch.order[j] ω)).curSt.activeSetᶜ ⊆ (sweepRunM sch ω d st0).st.activeSetᶜ :=
      fun i hi => by
        refine Finset.compl_subset_compl.2 ?_
        have h1 := sweepSeq_act_end hP (k := sweepBd sch d j + (i + 1)) (by omega)
        rw [hend, hMs i hi, show (ofExec (sch.cfg sch.order[j]) _).act = _ from ofAcc_act _ _ _] at h1
        exact h1
    obtain ⟨Jl, Jf, h1, h2, h3, h4⟩ := trial_farF (n := sweepN sch d) hρ hL3 hI.hL hA hA0 hg0 hg hcs
      (hF _) hE hES ((hS j hj).accept_outer ha) htwo hT' hI.metric hactj hB hMs
      (j := m) (by omega) hball
    refine ⟨Jl, Jf, h1, fun p p' hp => by rw [hQ]; exact h2 p p' hp, h3, fun p p' => ?_⟩
    unfold farF; rw [hQ, hK]; exact h4 p p'
  | false =>
    obtain ⟨ω', hr⟩ := Option.ne_none_iff_exists'.1 (hC.retry _ ha)
    have hl : tileLen sch sch.order[j] (d sch.order[j]) = (sch.retryCfg sch.order[j]).numSlots + 1 := by
      unfold tileLen; rw [ha, hr]; rfl
    have hts : tileSeq sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j]) =
        trialSeq (sch.retryCfg sch.order[j]) (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j])
          (prefixAccM sch ω d st0 j).mass
          (sch.signOf (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j])) sch.A_pass ω'
          (accM sch (prefixAccM sch ω d st0 j)) := by unfold tileSeq; rw [ha, hr]; rfl
    have hQ : runQ0 sch d j = (sch.retryCfg sch.order[j]).Q_0 := by
      unfold runQ0; rw [dite_eq_left hj, ite_eq_right (by rw [ha]; decide)]
    have hK : runK0 sch d j = (sch.retryCfg sch.order[j]).K_0 := by
      unfold runK0; rw [dite_eq_left hj, ite_eq_right (by rw [ha]; decide)]
    have hroll : (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j]).activeSet =
        (prefixAccM sch ω d st0 j).st.activeSet := markPending_active _ _
    have hMs : ∀ i ≤ (sch.retryCfg sch.order[j]).numSlots,
        sweepSeq sch ω d st0 (sweepBd sch d j + (i + 1)) =
        ofExec (sch.retryCfg sch.order[j]) (runTileFreeM (sch.retryCfg sch.order[j])
          (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j]) (prefixAccM sch ω d st0 j).mass
          (sch.signOf (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j])) sch.A_pass i ω') :=
      fun i hi => by rw [hseq (i + 1) (by omega), hts]; rfl
    have hB : (ofAcc (sch.retryCfg sch.order[j]).t
        (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j])
        (prefixAccM sch ω d st0 j).mass).Same (sweepSeq sch ω d st0 (sweepBd sch d j)) := by
      rw [sweepSeq_bd j hj.le]
      have h := same_markPending (H.clock s) (prefixAccM sch ω d st0 j).st
        (hardAddM sch (prefixAccM sch ω d st0 j) sch.order[j]) (prefixAccM sch ω d st0 j).mass
      exact ⟨h.E_eq.symm, h.t_eq.symm, fun i => ⟨(h.core i).1.symm, (h.core i).2.1.symm,
        (h.core i).2.2.1.symm, (h.core i).2.2.2.symm⟩, fun i => (h.mass i).symm⟩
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
      have h1 := sweepSeq_act_end hP (k := sweepBd sch d j + (i + 1)) (by omega)
      rw [hend, hMs i hi, show (ofExec (sch.retryCfg sch.order[j]) _).act = _ from ofAcc_act _ _ _] at h1
      exact h1
    obtain ⟨Jl, Jf, h1, h2, h3, h4⟩ := trial_farF (n := sweepN sch d) hρ hL3 hI.hL hA hA0 hg0 hg hcs
      (hF' _) (hE.markPending _) hES' ((hS j hj).retry_outer ha ω' hr)
      (fun v hv => htwo v (hroll ▸ hv)) hT' hI.metric (hroll.le.trans hactj) hB hMs
      (j := m) (by omega) hball
    refine ⟨Jl, Jf, h1, fun p p' hp => by rw [hQ]; exact h2 p p' hp, h3, fun p p' => ?_⟩
    unfold farF; rw [hQ, hK]; exact h4 p p'

end Sweep

end

end Anderson3D.GapBIn
