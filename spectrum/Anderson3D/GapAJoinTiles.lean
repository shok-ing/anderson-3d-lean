import Anderson3D.GapAJoinEnergy
import Anderson3D.GapALBlkU
import Anderson3D.GapALegalFormRowOut
import Anderson3D.GapARetryRecSum
import Anderson3D.GapBIn36

/-!
# Join, form records 6: the block of a finished tile

* `trial_block`: `BlockRec` of the preconversion and the first `k` slots of a scheduled trial, from
  the caps, the facts of the deleted blocks at the prefixes before `k`, the second record at `k`, a row
  bound and a far bound.
* `preFacts_of_outer`: the facts of the deleted blocks for a trial with the outer bounds.
-/

namespace Anderson3D.GapAJoin

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapALegalForm Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK PreFacts
open Anderson3D.OrdinaryTile.GapARetry
open AndersonTools TrialUpdates

noncomputable section

variable {P : ScaleParams}

/-- **One trial with its preconversion**, given the inverse of the deleted blocks (`hdel`). No clock
threshold enters except the one of the schedule. -/
theorem trial_block_of {H : HorizonConfig P} (I : SchedInp P H) (s : Fin H.m)
    (i : Fin (I.grid s).nT) (aux : Bool) {c : FarConst} {st1 : GlobalStageState H.L}
    {m : Torus3D H.L → ℝ} {σ₁ : Torus3D H.L → Bool} {ω : TileOmega P H (I.cfg s i aux)}
    {base : Torus3D H.L → ℂ} {kM k : ℕ} {A₀ : Finset (Torus3D H.L)} {ρ D Cp A_pass C_pre : ℝ}
    {Bs : MassState H.L}
    {F : ({i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) → (Torus3D H.L → ℂ) → ℝ}
    (hdel : ∀ st : TileExecState P H (I.cfg s i aux), PreFacts (I.cfg s i aux) A_pass C_pre st →
      ∀ V, GapTrans.DelP (I.cfg s i aux) st V → IsUnit (elimB V (GapAPre.portW (I.cfg s i aux) st)).det) :
    H.clock s.val ≤ schedTstar I.B →
    TrialCaps c (I.cfg s i aux) st1 m σ₁ A_pass ω base kM → st1.activeSet ⊆ A₀ → k ≤ kM →
    (∀ j < k, PreFacts (I.cfg s i aux) A_pass C_pre
      (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass j ω)) →
    GapAL.LNGood (I.cfg s i aux) (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass k ω) →
    0 ≤ ρ →
    (∀ j ≤ k, ∀ a, 0 < tilePortMass2 (I.cfg s i aux)
        (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass j ω) a →
      portSite (I.cfg s i aux) a ∉ (I.cfg s i aux).slotList →
      |tileRow (I.cfg s i aux) (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass j ω) a -
        tileRow (I.cfg s i aux) (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass 0 ω) a| ≤ ρ) →
    0 ≤ D →
    ConvStep (I.cfg s i aux).Q_0 D Bs
      (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass 0 ω)) →
    (∀ x ∈ Bs.act, ((ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass 0 ω)).site x).rExact.im =
      (Bs.site x).rExact.im) →
    (∀ x ∈ Bs.act, Bs.A x ≠ 0) →
    (∀ x ∈ Bs.act, |massP (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass 0 ω)) x| ≤ Cp) →
    (∀ f v, ∃ z : ℂ, ∑ j ∈ Finset.range k,
      (|stepFar (P := P) A₀ (I.cfg s i aux)
          (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass j ω))
          (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass (j + 1) ω)) f| +
        stepCross A₀ (I.cfg s i aux)
          (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass j ω))
          (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass (j + 1) ω)) f z) ≤ F f v) →
    BlockRec P A₀ (H.clock 0 * H.clock s.val) (trialSeq (I.cfg s i aux) st1 m σ₁ A_pass ω Bs) 0 (k + 1)
      (boxQ A₀ (I.cfg s i aux)) (boxRa I s i)
      (4 * (Cp ^ 2 * D) + 650 * ((1 / 2 : ℝ) * H.clock s.val ^ (Freedman.aStarPar / 2)) + ρ) F := by
  intro htS h hA0 hk hF hg hρ hrow hD hconv him hAB
    hPm hfar f v
  have hL : 3 ≤ H.L := by
    have h1 := boxRad_lt I s htS
    have h2 : 1 ≤ boxRad H s.val I.B := le_trans (side_pos H s.val) (Nat.le_add_left _ _)
    omega
  have hKQ : (I.cfg s i aux).K_0 ⊆ (I.cfg s i aux).Q_0 :=
    (I.K0_sub_test s i aux).trans (enl_mono _ (Nat.le_add_right _ _))
  obtain ⟨y, hy⟩ := (I.grid s).tile_nonempty i
  have hyQ : y ∈ (I.cfg s i aux).Q_0 := hKQ ((I.mem_K0_iff s i aux y).2
    ⟨y, by rw [I.cfg_Qtile]; exact hy, by
      have h0 : ResetGeom.torusLinfDist H.L y y = 0 := by
        simp [ResetGeom.torusLinfDist, ResetGeom.zmodDist]
      rw [h0]; exact Nat.zero_le _⟩)
  obtain ⟨z, hz⟩ := hfar f v
  have h1 := tile_rec_le hL (h.mono hk) hA0 hKQ (resPortOf _ y hyQ)
    (fun j hj x hx => P.hcr_pos.le.trans ((hF j hj).r x hx).1)
    (fun j hj V hV => hdel _ (hF j hj) V hV)
    (by norm_num : (0 : ℝ) ≤ 650)
    (fun w ε hε hw g v => gForm_local_cfg I s htS i aux hε hw g v)
    le_rfl hg hρ hrow f v (fun _ => z)
  have h2 : |globRec P A₀ Bs (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass 0 ω)) f| ≤ _ :=
    conv_energy (A₀ := A₀) hD hconv him hAB
      (fun x hx => h.A_ne 0 (Nat.zero_le _) x (by rw [hconv.act]; exact hx)) hPm (by linarith [P.hw_lt_quarter]) P.hq_lt1.le f v
  have h3 : ∑ j ∈ Finset.range k, (|stepFar (P := P) A₀ (I.cfg s i aux)
        (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass j ω))
        (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass (j + 1) ω)) f| +
      stepCross A₀ (I.cfg s i aux) (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass j ω))
        (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass (j + 1) ω)) f z) ≤ F f v := hz
  rw [Finset.sum_add_distrib] at h3
  have h4 := Finset.abs_sum_le_sum_abs (fun j => stepFar (P := P) A₀ (I.cfg s i aux)
        (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass j ω))
        (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass (j + 1) ω)) f) (Finset.range k)
  rw [← Finset.range_eq_Ico, Finset.sum_range_succ']
  change |∑ j ∈ Finset.range k, globRec P A₀
      (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass j ω))
      (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass (j + 1) ω)) f +
      globRec P A₀ Bs (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass 0 ω)) f| ≤ _
  have hb : 0 ≤ (H.clock 0 * H.clock s.val)⁻¹ :=
    inv_nonneg.2 (mul_pos (H.clock_pos _) (H.clock_pos _)).le
  have h5 : ∑ p ∈ Finset.univ.filter (fun p : {i // i ∈ A₀} ⊕ {i // i ∈ A₀} =>
      portSiteOf p ∈ (I.cfg s i aux).Q_0), ‖f p - v (portSiteOf p)‖ ^ 2 ≤
      splitE portSiteOf (H.clock 0 * H.clock s.val) (boxQ A₀ (I.cfg s i aux)) (boxRa I s i) f v := by
    unfold splitE
    refine le_add_of_le_of_nonneg (le_of_eq rfl) (mul_nonneg hb ?_)
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 4 * (Cp ^ 2 * D) by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [add_assoc, add_mul]
  have h7 : (I.cfg s i aux).t = H.clock s.val := rfl
  rw [h7] at h1
  linarith

/-- **One trial with its preconversion.** The threshold is chosen before `σ`: it depends only on `fld P₀`,
`C_pre`, `A_pass` and the cascade cap. -/
theorem trial_block (P₀ : ScaleParams) (A_pass C_pre : ℝ) (B : ℕ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams), GapAUniform.fld P = GapAUniform.fld P₀ →
      ∀ (H : HorizonConfig P) (I : SchedInp P H) (s : Fin H.m)
      (i : Fin (I.grid s).nT) (aux : Bool) (c : FarConst) (st1 : GlobalStageState H.L)
      (m : Torus3D H.L → ℝ) (σ₁ : Torus3D H.L → Bool) (ω : TileOmega P H (I.cfg s i aux))
      (base : Torus3D H.L → ℂ) (kM k : ℕ) (A₀ : Finset (Torus3D H.L)) (ρ D Cp : ℝ)
      (Bs : MassState H.L)
      (F : ({i // i ∈ A₀} ⊕ {i // i ∈ A₀} → ℂ) → (Torus3D H.L → ℂ) → ℝ),
      I.B ≤ B → H.clock s.val ≤ t₀ → H.clock s.val ≤ schedTstar I.B →
      TrialCaps c (I.cfg s i aux) st1 m σ₁ A_pass ω base kM → st1.activeSet ⊆ A₀ → k ≤ kM →
      (∀ j < k, PreFacts (I.cfg s i aux) A_pass C_pre
        (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass j ω)) →
      GapAL.LNGood (I.cfg s i aux) (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass k ω) →
      0 ≤ ρ →
      (∀ j ≤ k, ∀ a, 0 < tilePortMass2 (I.cfg s i aux)
          (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass j ω) a →
        portSite (I.cfg s i aux) a ∉ (I.cfg s i aux).slotList →
        |tileRow (I.cfg s i aux) (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass j ω) a -
          tileRow (I.cfg s i aux) (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass 0 ω) a| ≤ ρ) →
      0 ≤ D →
      ConvStep (I.cfg s i aux).Q_0 D Bs
        (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass 0 ω)) →
      (∀ x ∈ Bs.act, ((ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass 0 ω)).site x).rExact.im =
        (Bs.site x).rExact.im) →
      (∀ x ∈ Bs.act, Bs.A x ≠ 0) →
      (∀ x ∈ Bs.act, |massP (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass 0 ω)) x| ≤ Cp) →
      (∀ f v, ∃ z : ℂ, ∑ j ∈ Finset.range k,
        (|stepFar (P := P) A₀ (I.cfg s i aux)
            (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass j ω))
            (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass (j + 1) ω)) f| +
          stepCross A₀ (I.cfg s i aux)
            (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass j ω))
            (ofExec _ (runTileFreeM (I.cfg s i aux) st1 m σ₁ A_pass (j + 1) ω)) f z) ≤ F f v) →
      BlockRec P A₀ (H.clock 0 * H.clock s.val) (trialSeq (I.cfg s i aux) st1 m σ₁ A_pass ω Bs) 0 (k + 1)
        (boxQ A₀ (I.cfg s i aux)) (boxRa I s i)
        (4 * (Cp ^ 2 * D) + 650 * ((1 / 2 : ℝ) * H.clock s.val ^ (Freedman.aStarPar / 2)) + ρ) F := by
  obtain ⟨X, t₀, -, ht₀, hblk⟩ := blk_of_prestate_unif P₀ A_pass C_pre B
  refine ⟨t₀, ht₀, ?_⟩
  intro P hP H I s i aux c st1 m σ₁ ω base kM k A₀ ρ D Cp Bs F hB ht htS
  exact trial_block_of I s i aux (fun st h V hV =>
    (hblk P hP H s.val _ (I.cfg s i aux) st hB ht h V hV).dU) htS

/-! ### A finished trial -/

section Done

variable {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {K : RowConst} {R : RunConst} {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ}
  {σ₀ : Torus3D H.L → Bool} {A_pass : ℝ} {ω : TileOmega P H T}

/-- What is known of a trial that was committed. -/
structure DoneTrial (K : RowConst) (R : RunConst) (T : TileConfig P H s l) (A_pass Rv η : ℝ)
    (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool)
    (ω : TileOmega P H T) (T' : Finset (Torus3D H.L)) : Prop where
  entry : EntryOK K R T.t st0 mass0
  sites : EntrySites T Rv η (P.C_A + 2) σ₀ st0 mass0
  outer : GapLoc.OuterBound T A_pass fun k => runTileFreeM T st0 mass0 σ₀ A_pass k ω
  two : ∀ v ∈ st0.activeSet, mass0 v = 1 ∨ mass0 v = P.q
  term : ∀ k ≤ T.numSlots, (runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.activeSetᶜ ⊆ T'
  metric : ∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 - K.b ≤
    ResetGeom.collapsedDist H.L T' x y

/-- Constants and geometry of a tile. -/
structure DoneFit (K : RowConst) (R : RunConst) (T : TileConfig P H s l) (A_pass Rv η : ℝ) : Prop where
  Lb : 4 * (Nat.ceil (2 * K.b) + 2) + 2 < H.L
  A_ge : 1 ≤ A_pass
  g_le : max R.g (R.W₀ / R.m) ≤ A_pass
  coord : CoordSmall P H η
  fits : TrialFits K R T A_pass Rv η

lemma DoneFit.L3 {Rv η : ℝ} (h : DoneFit K R T A_pass Rv η) : 3 ≤ H.L := by
  have := h.Lb; omega

lemma done_caps {Rv η ρ₁ : ℝ} (hρ : ρ₁ < 1) (hA0 : 0 ≤ A_pass) (hF : DoneFit K R T A_pass Rv η)
    {T' : Finset (Torus3D H.L)} (h : DoneTrial K R T A_pass Rv η st0 mass0 σ₀ ω T') :
    TrialCaps (farK K A_pass hA0 ρ₁ hρ) T st0 mass0 σ₀ A_pass ω (ofAcc T.t st0 mass0).diag T.numSlots :=
  trialCaps_of_outer hρ hF.L3 hF.Lb hF.A_ge hF.g_le hF.coord hF.fits h.entry h.sites h.outer h.two h.term
    h.metric

/-- Lag at every prefix of a finished trial. -/
lemma done_lag {Rv η ρ₁ R₁ : ℝ} (hρ : ρ₁ < 1) (hA0 : 0 ≤ A_pass) (hF : DoneFit K R T A_pass Rv η)
    {T' : Finset (Torus3D H.L)} (h : DoneTrial K R T A_pass Rv η st0 mass0 σ₀ ω T')
    (hR₁ : ∀ x, x ∉ T.Q_test → ∀ z ∈ T.K_0, R₁ ≤ dR x z) {k : ℕ} (hk : k ≤ T.numSlots) :
    ∀ x ∈ (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act,
      ‖(ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).U x‖ ≤ R.Λ + R.convErrU K +
        outerU (farK K A_pass hA0 ρ₁ hρ) T.t R₁ T.numSlots T.K_0.card := by
  intro x hx
  have hc := done_caps hρ hA0 hF h
  set c := farK K A_pass hA0 ρ₁ hρ with hcdef
  have hactE : ∀ k, (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act =
      (runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.activeSet := fun k => ofAcc_act _ _ _
  have hp : 0 ≤ c.C_A * (c.cG * (T.K_0.card * Real.exp (-(c.ν * R₁))) ^ 2) := by
    have := c.C_A_nn; have := c.cG_nn; positivity
  have ht : (0 : ℝ) ≤ 2 * T.t ^ Freedman.sPar := by
    have := Real.rpow_nonneg T.t_pos.le Freedman.sPar; linarith
  have h0 := trial_alive hc hk hx (Nat.zero_le k)
  have h1 := lag_init (σ₀ := σ₀) (A_pass := A_pass) (ω := ω) h.entry x h0
  have h2 : ‖(ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).U x -
      (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)).U x‖ ≤
        outerU c T.t R₁ T.numSlots T.K_0.card := by
    unfold outerU
    by_cases hQ : x ∈ T.Q_test
    · have g1 := (tracked_runTileFreeM T st0 mass0 σ₀ A_pass k ω).U x (hactE k ▸ hx)
      have g2 := (h.outer.records k hk).U x hQ
      rw [g1] at g2
      rw [ofExec_U (hc.ok k hk).hHG (hactE k ▸ hx),
        ofExec_U (hc.ok 0 (Nat.zero_le _)).hHG (hactE 0 ▸ h0)]
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) T.numSlots) hp
      exact g2.trans (by linarith)
    · have hs : x ∉ T.slotList := fun hs => hQ (T.hslots_sub_test (List.mem_toFinset.2 hs))
      refine (lag_change hc hs (hR₁ x hQ) hk hx).trans ?_
      have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hk) hp
      linarith
  have h3 := norm_le_norm_add_norm_sub' ((ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).U x)
    ((ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass 0 ω)).U x)
  linarith

/-- **The facts of the deleted blocks at every prefix of a finished trial.** -/
theorem preFacts_of_outer {Rv η R₁ C_pre c₁ C_m : ℝ} (hF : DoneFit K R T A_pass Rv η)
    {T' : Finset (Torus3D H.L)} (h : DoneTrial K R T A_pass Rv η st0 mass0 σ₀ ω T')
    (hR₁ : ∀ x, x ∉ T.Q_test → ∀ z ∈ T.K_0, R₁ ≤ dR x z)
    (hbuf : ∀ x ∈ T.Q_tile, ∀ y : Torus3D H.L, y ∉ T.Q_0 →
      T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L x y : ℝ))
    (hC : 1 ≤ C_pre) (hc₁ : 0 < c₁) (hKc : K.c = c₁ * T.t) (hKb : K.b = C_m * T.t ^ (-1.03 : ℝ))
    (hC1 : 2 / c₁ ≤ C_pre) (hC2 : 24 / c₁ ≤ C_pre) (hC3 : C_m ≤ C_pre)
    (hU : R.Λ + R.convErrU K + outerU (farK K A_pass (zero_le_one.trans hF.A_ge) 0 zero_lt_one) T.t R₁
      T.numSlots T.K_0.card ≤ C_pre * T.t ^ Freedman.aStarPar) {k : ℕ} (hk : k ≤ T.numSlots) :
    PreFacts T A_pass C_pre (runTileFreeM T st0 mass0 σ₀ A_pass k ω) := by
  have hA0 : 0 ≤ A_pass := zero_le_one.trans hF.A_ge
  have hcap := done_caps zero_lt_one hA0 hF h
  have hCA := C_A_pos P
  have hC0 : 0 ≤ P.C_A + 3 := by linarith
  have hent := entryCoord_init (by linarith) hF.fits.conv h.sites
  rw [show P.C_A + 2 + 1 = P.C_A + 3 by ring] at hent
  have hact0 : ∀ j, (runTileFreeM T st0 mass0 σ₀ A_pass j ω).curSt.activeSet ⊆ st0.activeSet := fun j => by
    have h1 := (tracked_runTileFreeM T st0 mass0 σ₀ A_pass j ω).act
    rwa [init_act] at h1
  have hmid : ∀ j ≤ T.numSlots, ∀ a ∈ T.K_0, a ∈ (runTileFreeM T st0 mass0 σ₀ A_pass j ω).curSt.activeSet →
      ∀ b ∈ T.K_0, b ∈ (runTileFreeM T st0 mass0 σ₀ A_pass j ω).curSt.activeSet →
        ‖(runTileFreeM T st0 mass0 σ₀ A_pass j ω).fullG a b‖ ≤ 2 * A_pass :=
    fun j hj a ha haa b hb hba => hcap.mid j hj a ha (hact0 j haa) b hb (hact0 j hba)
  have hm := struct_free T st0 mass0 σ₀ ω hF.A_ge hC0 hF.coord hF.fits.small hent
    (matCore_init hF.L3 h.entry σ₀) hmid k hk (hcap.no_alarm k hk)
  have hI := runTileFreeM_inv T st0 mass0 σ₀ A_pass ω k hk (hcap.no_alarm k hk)
  have hsite := fun i (hi : i ∈ (runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.activeSet) =>
    siteOK_of_stInv hF.coord hent hI i (Finset.mem_filter.1 hi).2
  have hms := ofExec_eq_msOf hm.mass_term
  have hactE : (ofExec T (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act =
      (runTileFreeM T st0 mass0 σ₀ A_pass k ω).curSt.activeSet := ofAcc_act _ _ _
  have hdec : (msOf (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).Decay K.g₀ K.g (2 * K.ν) := by
    have hdamp : ∀ i ∈ (msOf (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).act,
        K.c ≤ (msOf (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).mass i *
          (msOf (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).t *
            ((msOf (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).site i).rExact.im := fun i hi => by
      have h1 := hsite i hi
      exact hF.fits.fits.c_le.trans (mul_le_mul (mul_le_mul_of_nonneg_right h1.mass_lo T.t_pos.le) h1.r_lo
        P.hcr_pos.le (mul_nonneg (P.hq0.le.trans h1.mass_lo) T.t_pos.le))
    have h2 : 2 * K.ν = K.c / 48 := by unfold RowConst.ν; ring
    rw [h2]
    exact (msOf (runTileFreeM T st0 mass0 σ₀ A_pass k ω)).decay hF.Lb K.hc K.hc12 hdamp
      (h.term k hk) h.metric
  refine
    { C_ge := hC
      HG := hm.inv
      sqA := hm.sqA
      mass := fun i hi => ⟨(hsite i hi).mass_lo, (hsite i hi).mass_hi⟩
      r := fun i hi => ⟨(hsite i hi).r_lo, (hsite i hi).r_hi⟩
      A := fun i hi => by
        rw [tileSiteA_eq_siteAv]; exact ⟨(hsite i hi).A_lo, (hsite i hi).A_hi⟩
      U := fun i hi => ?_
      pass := fun a ha haa b hb hba => hmid k hk a ha haa b hb hba
      dec := exp_tail hm hc₁ hKc hKb hdec hC1 hC2 hC3
      buf := hbuf }
  have h1 := done_lag zero_lt_one hA0 hF h hR₁ hk i (hactE ▸ hi)
  rw [hms, msOf_U hm] at h1
  exact h1.trans hU

/-- `rowRho` increases with the bounds of the lag and of the diagonal. -/
lemma rowRho_mono (c : FarConst) {t u u' G G' Pm Cr μ R' : ℝ} {kM NK : ℕ} (ht : 0 ≤ t) (hPm : 0 ≤ Pm)
    (hCr : 0 ≤ Cr) (hu : u ≤ u') (hG0 : 0 ≤ G) (hG : G ≤ G') :
    rowRho c t u G Pm Cr μ R' kM NK ≤ rowRho c t u' G' Pm Cr μ R' kM NK := by
  have h1 := c.C_A_nn; have h2 := c.C_ρ_nn
  unfold rowRho
  gcongr

end Done

end

end Anderson3D.GapAJoin
