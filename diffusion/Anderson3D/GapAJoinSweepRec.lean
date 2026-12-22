import Anderson3D.GapAJoinTiles
import Anderson3D.GapALegalFormTileRho
import Anderson3D.GapARetryRecSmall
import Anderson3D.GapAPreTile

/-!
# Join, form records 7: the blocks of the finished tiles of a sweep

* `DoneNum`, `exists_doneNum`: the numeric bounds for finished tiles, below one clock that depends on
  the row constants only.
* `done_block`: `BlockRec` of a whole scheduled trial with the outer bounds.
* `sweep_tile_done`: the committed trial at position `a` of a sweep as a `DoneTrial`.
* **`sweep_block`**: `BlockRec` of the steps of tile `a` of `sweepSeq`, with the error `327 formClk`, from
  `StageIn` and `BeforeIn` at a position `j > a`. For `j = order.length` this is the whole sweep.
-/

namespace Anderson3D.GapAJoin

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapALegalForm Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.GapBIn Anderson3D.Multiscale
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK PreFacts
open Anderson3D.OrdinaryTile.GapARetry
open AndersonTools TrialUpdates

noncomputable section

/-! ### Numeric bounds -/

/-- Lower bound of `C_pre` for finished tiles. -/
def doneC (p : RowPar) : ℝ := max 33004 (max (24 / p.c₀) p.Cmet)

/-- **Numeric bounds for finished tiles** at the clock `t`. -/
structure DoneNum (p : RowPar) {Cin : ℝ} (hCin : 0 ≤ Cin) {A_pass : ℝ} (hA0 : 0 ≤ A_pass) (ρ₁ : ℝ)
    (hρ : ρ₁ < 1) (t : Clk) : Prop where
  lag : ∀ n NK : ℕ, (n : ℝ) ≤ (rowK p t).N → (NK : ℝ) ≤ (rowK p t).N →
    (rowR p CH_nn hCin t).Λ + (rowR p CH_nn hCin t).convErrU (rowK p t) +
      outerU (farK (rowK p t) A_pass hA0 ρ₁ hρ) t ((t : ℝ) ^ (-5 : ℝ)) n NK ≤
        33004 * (t : ℝ) ^ Freedman.aStarPar
  rho : ∀ n NK : ℕ, (n : ℝ) ≤ (rowK p t).N → (NK : ℝ) ≤ (rowK p t).N →
    rowRho (farK (rowK p t) A_pass hA0 ρ₁ hρ) t
      (outerU (farK (rowK p t) A_pass hA0 ρ₁ hρ) t ((t : ℝ) ^ (-5 : ℝ)) n NK)
      (((rowR p CH_nn hCin t).Λ + (rowR p CH_nn hCin t).convErrU (rowK p t) +
        outerU (farK (rowK p t) A_pass hA0 ρ₁ hρ) t ((t : ℝ) ^ (-5 : ℝ)) n NK + (rowK p t).C_ρ) / p.cA)
      (p.Cr / p.cA) p.Cr ((rowK p t).c / 96) ((t : ℝ) ^ (-5 : ℝ)) n NK ≤ formClk t
  conv : 4 * ((p.Cr / p.cA) ^ 2 * convD (rowK p t) (rowR p CH_nn hCin t)) ≤ formClk t

/-- The bounds hold below one clock. -/
theorem exists_doneNum (P₀ : ScaleParams) {Cin : ℝ} (hCin : 0 ≤ Cin) {A_pass : ℝ} (hA0 : 0 ≤ A_pass)
    {CD : ℝ} (hCD : 0 ≤ CD) {ρ₁ : ℝ} (hρ : ρ₁ < 1) (B : ℕ) (hC : 0 ≤ schedC B) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : Clk, (t : ℝ) ≤ t₀ →
      RowSmall (rowParOf P₀ (schedC B) CD A_pass hC hCD hA0) CH_nn hCin t →
      DoneNum (rowParOf P₀ (schedC B) CD A_pass hC hCD hA0) hCin hA0 ρ₁ hρ t := by
  obtain ⟨t₁, h1, k1⟩ := exists_lag_outer_at P₀ hA0 hCD hρ B
  obtain ⟨t₂, h2, k2⟩ := exists_rowRho_outer_at P₀ hA0 hCD hρ one_pos B
  obtain ⟨t₃, h3, k3⟩ := convFactor_small (p := rowParOf P₀ (schedC B) CD A_pass hC hCD hA0) CH_nn hCin
    (P₀.C_r / P₀.c_A)
  refine ⟨min t₁ (min t₂ t₃), lt_min h1 (lt_min h2 h3), fun t ht hS => ⟨fun n NK hn hK => ?_,
    fun n NK hn hK => ?_, k3 t (ht.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩⟩
  · exact k1 B le_rfl hC t (ht.trans (min_le_left _ _)) CH_nn hCin hS _ n NK le_rfl hn hK
  · have h := k2 B le_rfl hC t (ht.trans ((min_le_right _ _).trans (min_le_left _ _))) CH_nn hCin hS _ _
      n NK le_rfl le_rfl hn hK
    rw [one_mul] at h
    exact h

/-! ### One finished trial -/

variable {P : ScaleParams} {H : HorizonConfig P}

/-- **One finished trial of the schedule.** -/
theorem done_block (I : SchedInp P H) (s : Fin H.m) (i : Fin (I.grid s).nT) (aux : Bool)
    {CD A_pass Cin C_pre ρ₁ Rv η : ℝ} {hC : 0 ≤ schedC I.B} {hCD : 0 ≤ CD} {hA0 : 0 ≤ A_pass}
    {hCin : 0 ≤ Cin} {hρ₁ : ρ₁ < 1} {st1 : GlobalStageState H.L} {m : Torus3D H.L → ℝ}
    {σ₁ : Torus3D H.L → Bool} {ω : TileOmega P H (I.cfg s i aux)} {T' A₀ : Finset (Torus3D H.L)}
    {Bs : MassState H.L}
    (hdel : ∀ st : TileExecState P H (I.cfg s i aux), PreFacts (I.cfg s i aux) A_pass C_pre st →
      ∀ V, GapTrans.DelP (I.cfg s i aux) st V → IsUnit (elimB V (GapAPre.portW (I.cfg s i aux) st)).det)
    (htS : H.clock s.val ≤ schedTstar I.B)
    (hF : DoneFit (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val))
      (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCin (clkOf H s.val))
      (I.cfg s i aux) A_pass Rv η)
    (h : DoneTrial (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val))
      (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCin (clkOf H s.val))
      (I.cfg s i aux) A_pass Rv η st1 m σ₁ ω T')
    (hN : DoneNum (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) hCin hA0 ρ₁ hρ₁ (clkOf H s.val))
    (hCp : doneC (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) ≤ C_pre)
    (hact : st1.activeSet ⊆ A₀) (hsame : (ofAcc (H.clock s.val) st1 m).Same Bs) :
    BlockRec P A₀ (H.clock 0 * H.clock s.val) (trialSeq (I.cfg s i aux) st1 m σ₁ A_pass ω Bs) 0
      ((I.cfg s i aux).numSlots + 1) (boxQ A₀ (I.cfg s i aux)) (boxRa I s i)
      (327 * formClk (H.clock s.val))
      (farT (runWC P (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val)) A_pass hA0 ρ₁ hρ₁)
        (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val)).ν (H.clock s.val ^ (-6 : ℝ))
        (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val)).N (I.cfg s i aux).K_0
          (I.cfg s i aux).Q_0) := by
  set p := rowParOf P (schedC I.B) CD A_pass hC hCD hA0 with hp
  have ht0 := H.clock_pos s.val
  have hcap := done_caps hρ₁ hA0 hF h
  have hKQ : (I.cfg s i aux).K_0 ⊆ (I.cfg s i aux).Q_0 := hF.fits.test.trans (I.cfg s i aux).htest_sub_Q0
  have hld : ∀ x z : Torus3D H.L, (ResetGeom.torusLinfDist H.L x z : ℝ) ≤ dR x z := fun x z => by
    unfold dR; exact_mod_cast SchedInp.l1_ge_linf x z
  have hR₁ : ∀ x, x ∉ (I.cfg s i aux).Q_test → ∀ z ∈ (I.cfg s i aux).K_0,
      H.clock s.val ^ (-5 : ℝ) ≤ dR x z := fun x hx z hz => by
    have h1 := I.notMem_Qtest_nat s i aux hx hz
    exact ((le_buf5 H s.val).trans (by exact_mod_cast h1.le)).trans (hld x z)
  have hR₀ : ∀ x, x ∉ (I.cfg s i aux).Q_0 → ∀ z ∈ (I.cfg s i aux).K_0,
      H.clock s.val ^ (-5 : ℝ) ≤ dR x z := fun x hx => hR₁ x fun hc => hx ((I.cfg s i aux).htest_sub_Q0 hc)
  have hR₆ : ∀ x, x ∉ (I.cfg s i aux).Q_0 → ∀ z ∈ (I.cfg s i aux).K_0,
      H.clock s.val ^ (-6 : ℝ) ≤ dR x z := fun x hx z hz =>
    (I.notMem_Q0_linf s i aux hx (hF.fits.test hz)).trans (hld x z)
  have hNK : ((I.cfg s i aux).K_0.card : ℝ) ≤ (rowK p (clkOf H s.val)).N := hF.fits.card
  have hNS : ((I.cfg s i aux).numSlots : ℝ) ≤ (rowK p (clkOf H s.val)).N :=
    le_trans (by exact_mod_cast numSlots_le_card _) hNK
  have hlag := hN.lag _ _ hNS hNK
  have hrho := hN.rho _ _ hNS hNK
  have hg0 : 0 ≤ (rowR p CH_nn hCin (clkOf H s.val)).g :=
    div_nonneg (add_nonneg (rowΛ_nn p _) (rowK p (clkOf H s.val)).hCρ) p.m₀_pos.le
  have hC1 : 33004 ≤ C_pre := (le_max_left _ _).trans hCp
  have hC2 : 24 / p.c₀ ≤ C_pre := ((le_max_left _ _).trans (le_max_right _ _)).trans hCp
  have hC3 : p.Cmet ≤ C_pre := ((le_max_right _ _).trans (le_max_right _ _)).trans hCp
  have hpre : ∀ j ≤ (I.cfg s i aux).numSlots, PreFacts (I.cfg s i aux) A_pass C_pre
      (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass j ω) := fun j hj => by
    refine preFacts_of_outer (c₁ := p.c₀) (C_m := p.Cmet) hF h hR₁ (I.Q0_buffer s i aux) (by linarith)
      p.c₀_pos rfl ?_ ?_ hC2 hC3 ?_ hj
    · change p.Cmet * H.clock s.val ^ (-(103 / 100 : ℝ)) = p.Cmet * H.clock s.val ^ (-1.03 : ℝ)
      norm_num
    · exact (div_le_div_of_nonneg_right (by norm_num) p.c₀_pos.le).trans hC2
    · exact hlag.trans (mul_le_mul_of_nonneg_right hC1 (Real.rpow_pos_of_pos ht0 _).le)
  have hrow := tile_row_bound_outer hρ₁ hF.L3 hF.Lb hF.A_ge hF.g_le hF.coord hF.fits h.entry h.sites h.outer
    h.two h.term h.metric hR₀ hR₁
  have hactE : (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass 0 ω)).act = st1.activeSet :=
    (ofAcc_act _ _ _).trans (init_act _ st1 m σ₁)
  have hBact : Bs.act = st1.activeSet := hsame.act_eq.trans (ofAcc_act _ _ _)
  have hconv : ConvStep (I.cfg s i aux).Q_0
      (convD (rowK p (clkOf H s.val)) (rowR p CH_nn hCin (clkOf H s.val))) Bs
      (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass 0 ω)) :=
    convStep_of_entry (ω := ω) (A_pass := A_pass) (σ₀ := σ₁) h.entry hcap.slot_one
      (fun x hx => (hcap.coord 0 (Nat.zero_le _) x (by rw [hactE]; exact hx)).1) hsame
  have hmp := fun k (hk : k ≤ (I.cfg s i aux).numSlots) =>
    trial_massP (by linarith [C_A_pos P]) hF.coord hF.fits.conv h.sites hcap hk
  have hform : 0 < formClk (H.clock s.val) := formClk_pos ht0
  have key := trial_block_of (ρ := formClk (H.clock s.val))
    (D := convD (rowK p (clkOf H s.val)) (rowR p CH_nn hCin (clkOf H s.val))) (Cp := pCap P) (Bs := Bs)
    (F := farT (runWC P (rowK p (clkOf H s.val)) A_pass hA0 ρ₁ hρ₁) (rowK p (clkOf H s.val)).ν
      (H.clock s.val ^ (-6 : ℝ)) (rowK p (clkOf H s.val)).N (I.cfg s i aux).K_0 (I.cfg s i aux).Q_0)
    I s i aux hdel htS hcap hact le_rfl (fun j hj => hpre j hj.le) (h.outer.lnGood le_rfl) hform.le
    (fun j hj a ha hs => (hrow j hj a ha hs).trans hrho) (convD_nn _ _ hg0) hconv ?_ ?_ ?_ ?_
  · refine blockRec_mono (mul_pos (H.clock_pos _) ht0).le key ?_
    have h1 := hN.conv
    have h2 : 650 * ((1 / 2 : ℝ) * H.clock s.val ^ (Freedman.aStarPar / 2)) =
        325 * formClk (H.clock s.val) := by unfold formClk; ring
    rw [h2]
    change 4 * (pCap P ^ 2 * convD (rowK p (clkOf H s.val)) (rowR p CH_nn hCin (clkOf H s.val))) ≤
      formClk (H.clock s.val) at h1
    linarith
  · intro x hx
    rw [hBact] at hx
    have e1 : (Bs.site x).rExact = (st1.site x).rExact := (hsame.core x).2.2.2
    rw [e1]
    change (if x ∈ (I.cfg s i aux).preconvSet st1 then
      preconvertSite (m x * (I.cfg s i aux).t) (st1.site x) else st1.site x).rExact.im = _
    split_ifs
    · exact preconvertSite_im (mul_ne_zero (h.entry.mass_pos x hx).1.ne' ht0.ne') _
    · rfl
  · intro x hx
    rw [hBact] at hx
    rw [hsame.A_eq]
    exact norm_pos_iff.1 ((RunConst.m_pos _).trans_le (h.entry.A_ge x hx))
  · intro x hx
    rw [hBact] at hx
    obtain ⟨g1, g2⟩ := hmp 0 (Nat.zero_le _) x (by rw [hactE]; exact hx)
    rw [abs_of_nonneg g1]; exact g2
  · intro f v
    obtain ⟨z, hz⟩ := trial_far_le (A₀ := A₀) (b := 0) (Rq := H.clock s.val ^ (-6 : ℝ))
      (Ms := trialSeq (I.cfg s i aux) st1 m σ₁ A_pass ω Bs) hcap hKQ le_rfl
      hmp hF.fits.card hR₆ (fun n _ => by rw [Nat.zero_add]; rfl) f v
    refine ⟨z, le_trans (le_of_eq ?_) hz⟩
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.zero_add]
    rfl

/-! ### The committed trial of a sweep -/

section Sweep

variable {s : ℕ} {Ω : Type} {sch : SweepSchedule P H Ω s}
  {ω : Ω} {d : ∀ k, TileDecision sch k} {st0 : GlobalStageState H.L} {τ τ' hz : Torus3D H.L → Bool}
  {K : RowConst} {R : RunConst}

/-- **The committed trial at position `j`**, with its data at entry and its place in `sweepSeq`. `T'` is
any set with the metric bound that contains the terminals after tile `j`. -/
theorem sweep_tile_done {R₀ Rv η ηp εp : ℝ} {n : ℕ}
    (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' hz)
    (hcs : CoordSmall P H η) (hrm : SweepRoomSmall P H R₀ Rv) (h0 : StageSites P H s R₀ η st0)
    (hF : ∀ k, TrialFits K R (sch.cfg k) sch.A_pass Rv η)
    (j : ℕ) (hj : j < sch.order.length)
    (hE : EntryOK K R (H.clock s) (prefixAccM sch ω d st0 j).st (prefixAccM sch ω d st0 j).mass)
    (hactj : (prefixAccM sch ω d st0 j).st.activeSet ⊆ st0.activeSet)
    {T' : Finset (Torus3D H.L)}
    (hend : (sweepSeq sch ω d st0 (sweepBd sch d (j + 1))).actᶜ ⊆ T')
    (hmet : ∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 - K.b ≤
      ResetGeom.collapsedDist H.L T' x y)
    (hSw : SwInv sch st0 τ τ' hz j (prefixAccM sch ω d st0 j))
    (hre : (d sch.order[j]).accept = false → (d sch.order[j]).retry ≠ none)
    (hS : GapLoc.TileSound sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j]))
    (hn : sweepBd sch d (j + 1) ≤ n)
    (hP : StepPath st0.activeSet n (sweepSeq sch ω d st0) ηp εp) :
    sweepBd sch d (j + 1) = sweepBd sch d j + ((runCfg sch d j hj).numSlots + 1) ∧
    ∃ (st1 : GlobalStageState H.L) (mass1 : Torus3D H.L → ℝ) (σ₁ : Torus3D H.L → Bool)
      (ωT : TileOmega P H (runCfg sch d j hj)),
      DoneTrial K R (runCfg sch d j hj) sch.A_pass Rv η st1 mass1 σ₁ ωT T' ∧
      st1.activeSet ⊆ st0.activeSet ∧
      (ofAcc (H.clock s) st1 mass1).Same (sweepSeq sch ω d st0 (sweepBd sch d j)) ∧
      ∀ m ≤ (runCfg sch d j hj).numSlots, sweepSeq sch ω d st0 (sweepBd sch d j + (m + 1)) =
        ofExec _ (runTileFreeM (runCfg sch d j hj) st1 mass1 σ₁ sch.A_pass m ωT) := by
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
  have hP1 : StepPath st0.activeSet (sweepBd sch d (j + 1)) (sweepSeq sch ω d st0) ηp εp :=
    { hP with
      t_eq := fun k hk => hP.t_eq k (hk.trans_le hn)
      site := fun k hk => hP.site k (hk.trans_le hn) }
  have hsub : ∀ k ≤ sweepBd sch d (j + 1), (sweepSeq sch ω d st0 k).actᶜ ⊆ T' := fun k hk =>
    (Finset.compl_subset_compl.2 (sweepSeq_act_end hP1 hk)).trans hend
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
    have hB : (ofAcc (H.clock s) (prefixAccM sch ω d st0 j).st
        (prefixAccM sch ω d st0 j).mass).Same (sweepSeq sch ω d st0 (sweepBd sch d j)) := by
      rw [sweepSeq_bd j hj.le]
      exact ⟨rfl, rfl, fun i => MassState.CoreEq.refl _, fun i => rfl⟩
    have hT' : ∀ i ≤ (sch.cfg sch.order[j]).numSlots, (runTileFreeM (sch.cfg sch.order[j])
        (prefixAccM sch ω d st0 j).st (prefixAccM sch ω d st0 j).mass
        (sch.signOf (prefixAccM sch ω d st0 j).st) sch.A_pass i
        (sch.seed sch.order[j] ω)).curSt.activeSetᶜ ⊆ T' := fun i hi => by
      have h1 := hsub (sweepBd sch d j + (i + 1)) (by omega)
      rwa [hMs i hi, show (ofExec (sch.cfg sch.order[j]) _).act = _ from ofAcc_act _ _ _] at h1
    exact ⟨by rw [hlen, hl]; rfl, _, _, _, _,
      ⟨hE, hES, hS.accept_outer ha, htwo, hT', hmet⟩, hactj, hB, hMs⟩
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
    have hB : (ofAcc (H.clock s) (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j])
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
        ω').curSt.activeSetᶜ ⊆ T' := fun i hi => by
      have h1 := hsub (sweepBd sch d j + (i + 1)) (by omega)
      rwa [hMs i hi, show (ofExec (sch.retryCfg sch.order[j]) _).act = _ from ofAcc_act _ _ _] at h1
    exact ⟨by rw [hlen, hl]; rfl, _, _, _, _,
      ⟨hE.markPending _, hES', hS.retry_outer ha ω' hr, fun v hv => htwo v (hroll ▸ hv), hT', hmet⟩,
      hroll.le.trans hactj, hB, hMs⟩

end Sweep

/-! ### Tile `a` of the schedule, from the history before a position `j > a` -/

section Concrete

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  {F : SeedFam P_priv I pSite} {A_pass : ℝ}
  {signOf : GlobalStageState H.L → Torus3D H.L → Bool} {s : Fin H.m}
  {ω : FullOmega H.L H.m PrivCoord PrivVal} {d : ∀ k, TileDecision (sched F A_pass signOf s) k}
  {st0 : GlobalStageState H.L} {τ τ' hz ηs : Torus3D H.L → Bool} {CD R₀ Rv η : ℝ}
  {hC : 0 ≤ schedC I.B} {hCD : 0 ≤ CD} {hA0 : 0 ≤ A_pass} {hCsp : 0 ≤ P.C_sp} {j : ℕ}

lemma runCfg_sched (a : ℕ) (ha : a < (sched F A_pass signOf s).order.length) :
    ∃ aux : Bool, runCfg (sched F A_pass signOf s) d a ha =
      I.cfg s ((sched F A_pass signOf s).order[a]) aux := by
  unfold runCfg
  cases (d (sched F A_pass signOf s).order[a]).accept
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

/-- **The record bound of tile `a < j`** along `sweepSeq`, from the stage data and the history before `j`.
The error is `327 formClk`; the far part is `farT` with the boxes of the tile, which are the same for the
first trial and for the retry. -/
theorem sweep_block {C_pre ρ₁ : ℝ} {hρ₁ : ρ₁ < 1} (hS : StageIn I CD A_pass R₀ Rv η hC hCD hA0 hCsp s ηs st0)
    (h : BeforeIn F A_pass signOf s ω d st0 τ τ' hz j)
    (hdel : ∀ i aux (st : TileExecState P H (I.cfg s i aux)), PreFacts (I.cfg s i aux) A_pass C_pre st →
      ∀ V, GapTrans.DelP (I.cfg s i aux) st V → IsUnit (elimB V (GapAPre.portW (I.cfg s i aux) st)).det)
    (hN : DoneNum (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) hCsp hA0 ρ₁ hρ₁ (clkOf H s.val))
    (hCp : doneC (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) ≤ C_pre)
    {ηp εp : ℝ} (hP : StepPath st0.activeSet (sweepBd (sched F A_pass signOf s) d j)
      (sweepSeq (sched F A_pass signOf s) ω d st0) ηp εp)
    {a : ℕ} (haj : a < j) (ha : a < (sched F A_pass signOf s).order.length) :
    BlockRec P st0.activeSet (H.clock 0 * H.clock s.val) (sweepSeq (sched F A_pass signOf s) ω d st0)
      (sweepBd (sched F A_pass signOf s) d a) (sweepBd (sched F A_pass signOf s) d (a + 1))
      (boxQ st0.activeSet (I.cfg s ((sched F A_pass signOf s).order[a]) false))
      (boxRa I s ((sched F A_pass signOf s).order[a])) (327 * formClk (H.clock s.val))
      (farT (runWC P (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val)) A_pass hA0 ρ₁ hρ₁)
        (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val)).ν (H.clock s.val ^ (-6 : ℝ))
        (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val)).N
        (I.cfg s ((sched F A_pass signOf s).order[a]) false).K_0
        (I.cfg s ((sched F A_pass signOf s).order[a]) false).Q_0) := by
  obtain ⟨d', B, N, hM⟩ := h.metric
  obtain ⟨hI, hcut, hSw, -⟩ := runInputs_cut F A_pass signOf s ω d st0 hS.row hS.clock hS.A_ge hS.A_diag
    hS.A_pair hS.lam hS.lam_r hS.shift hS.coord hS.room hS.small hS.legal hS.stage hS.sites h.truth h.retry
    h.sound hM
  have hfit := fun k aux => trialFits_sched A_pass s hS.lam hS.lam_r hS.shift hS.row k aux (hS.small k aux).1
    (hS.small k aux).2.1 (hS.small k aux).2.2
  have hE := hI.entry_all a ha.le
  rw [hcut a haj.le ha.le] at hE
  have hrunM : ∀ i ≤ j, i ≤ (sched F A_pass signOf s).order.length →
      runM (sched F A_pass signOf s) ω (cutDec d j) st0 i = runM (sched F A_pass signOf s) ω d st0 i :=
    fun i h1 h2 => by unfold runM; rw [hcut i h1 h2]
  have hactj : (prefixAccM (sched F A_pass signOf s) ω d st0 a).st.activeSet ⊆ st0.activeSet := by
    have h1 := runM_act_anti (ω := ω) (d := cutDec d j) (st0 := st0) (Nat.zero_le a) ha.le
    rw [hI.matches_in.act_eq, hrunM a haj.le ha.le] at h1
    unfold runM accM at h1; rwa [ofAcc_act] at h1
  have hend : (sweepSeq (sched F A_pass signOf s) ω d st0
      (sweepBd (sched F A_pass signOf s) d (a + 1))).actᶜ ⊆
      (sweepRunM (sched F A_pass signOf s) ω (cutDec d j) st0).st.activeSetᶜ := by
    refine Finset.compl_subset_compl.2 ?_
    rw [sweepSeq_bd _ ha, ← hrunM (a + 1) haj ha]
    have h1 := runM_act_anti (ω := ω) (d := cutDec d j) (st0 := st0)
      (show a + 1 ≤ (sched F A_pass signOf s).order.length from ha) le_rfl
    have h2 : (runM (sched F A_pass signOf s) ω (cutDec d j) st0
        (sched F A_pass signOf s).order.length).act =
          (sweepRunM (sched F A_pass signOf s) ω (cutDec d j) st0).st.activeSet := by
      unfold runM accM; rw [prefixAccM_length, ofAcc_act]
    rwa [h2] at h1
  have hd := sweep_tile_done (sched_valid F A_pass signOf s) h.truth hS.coord hS.room hS.sites
    (fun k => hfit k false) a ha hE hactj hend hI.metric (hSw a haj.le ha.le) (h.retry a ha haj)
    (h.sound a ha haj) (sweepBd_mono (show a + 1 ≤ j from haj)) hP
  obtain ⟨aux, haux⟩ := runCfg_sched (d := d) a ha
  rw [haux] at hd
  obtain ⟨hlen, st1, m1, σ₁, ωT, hD, hact, hsame, hMs⟩ := hd
  have hF : DoneFit (rowK (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) (clkOf H s.val))
      (rowR (rowParOf P (schedC I.B) CD A_pass hC hCD hA0) CH_nn hCsp (clkOf H s.val))
      (I.cfg s ((sched F A_pass signOf s).order[a]) aux) A_pass Rv η :=
    ⟨hI.hL, hS.A_ge, max_le (hS.row.green.trans hS.A_diag) (hS.row.pass.trans hS.A_pair), hS.coord,
      hfit _ _⟩
  have hb := done_block I s _ aux (hdel _ _) hS.clock hF hD hN hCp hact hsame
  rw [hlen]
  refine blockRec_shift hb fun k hk => ?_
  cases k with
  | zero => rfl
  | succ k => exact hMs k (by omega)

end Concrete

end

end Anderson3D.GapAJoin
