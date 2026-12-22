import Anderson3D.GapAPreEntry
import Anderson3D.GapAPassPre

/-!
# Part A, prestates: every field of `TilePrestateCondP` except the two forms

`TileFits` (geometry and smallness of one tile), `EntryData` (the accumulator state before the
trial). `prefix_core`: the structural facts and the caps at every unstopped prefix.
`prestateP_of_forms`: these facts and the two comparison forms give `TilePrestateCondP`.
The configuration, the accumulator state, the masses, the signs and the sample are arbitrary.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open Anderson3D.GapALegal
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- The metric bound for the terminal set of a state. -/
def MetricOK (B : ℝ) (st : TileExecState P H T) : Prop :=
  ∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 - B ≤
    ResetGeom.collapsedDist H.L (msOf st).actᶜ x y

/-- Geometry and smallness of one tile, for the row constants `K`, `Rc`. -/
structure TileFits (T : TileConfig P H s l) (K : RowConst) (Rc : RunConst)
    (A_pass C0 R η : ℝ) : Prop where
  A_ge : 1 ≤ A_pass
  A_diag : Rc.g ≤ A_pass
  A_pair : Rc.W₀ / Rc.m ≤ A_pass
  C0_nn : 0 ≤ C0
  L_big : 4 * (Nat.ceil (2 * K.b) + 2) + 2 < H.L
  K0_test : T.K_0 ⊆ T.Q_test
  buf : ∀ i, i ∉ T.Q_test → ∀ z ∈ T.K_0, T.t ^ (-5 : ℝ) ≤ dR i z
  coord : CoordSmall P H η
  tile : TileSmall T A_pass (C0 + 1)
  conv : ConvSmall T R η
  rows : RowFits K T A_pass (C0 + 1)
  tail : TailSmall K T
  convErr : ConvErrSmall K Rc T

/-- **The entering passive bounds**: at two sites active at entry the inverse and its weighted size
are at most `A_pass`, from the diagonal bound, the pair bound and the lower bound of `|A|`. -/
theorem entry_pass {K : RowConst} {Rc : RunConst} {t A_pass : ℝ} {st0 : GlobalStageState H.L}
    {mass0 : Torus3D H.L → ℝ} (h : EntryOK K Rc t st0 mass0) (hg : Rc.g ≤ A_pass)
    (hW : Rc.W₀ / Rc.m ≤ A_pass) {i j : Torus3D H.L} (hi : i ∈ st0.activeSet)
    (hj : j ∈ st0.activeSet) : ‖(ofAcc t st0 mass0).res i j‖ ≤ A_pass ∧
      torusSpatialWeight H.L i j * ‖(ofAcc t st0 mass0).res i j‖ ≤ A_pass := by
  by_cases hij : i = j
  · subst hij
    have h1 := (h.green_le i hi).trans hg
    exact ⟨h1, by rw [weight_self, one_mul]; exact h1⟩
  · have hm := Rc.m_pos
    have hw1 : 1 ≤ wt i j := by
      unfold wt
      exact Real.one_le_rpow (by linarith [(Nat.cast_nonneg (ResetGeom.torusLinfDist H.L i j) :
        (0 : ℝ) ≤ _)]) (by unfold Freedman.betaPar; norm_num)
    have h1 : wt i j * ‖(ofAcc t st0 mass0).res i j‖ ≤ Rc.W₀ / Rc.m := by
      rw [le_div_iff₀ hm]
      refine le_trans ?_ (h.pair_le i hi j hj hij)
      have h2 : Rc.m * ‖(ofAcc t st0 mass0).res i j‖ ≤ (ofAcc t st0 mass0).W i j := by
        unfold MassState.W
        have hsi := Real.sqrt_le_sqrt (h.A_ge i hi)
        have hsj := Real.sqrt_le_sqrt (h.A_ge j hj)
        have h3 := mul_le_mul hsi hsj (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        rw [Real.mul_self_sqrt hm.le] at h3
        calc _ ≤ _ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
          _ = _ := by ring
      calc _ = wt i j * (Rc.m * ‖(ofAcc t st0 mass0).res i j‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (wt_nonneg i j)
    refine ⟨?_, h1.trans hW⟩
    calc _ = 1 * ‖(ofAcc t st0 mass0).res i j‖ := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)
      _ ≤ _ := h1.trans hW

/-- The accumulator state before the trial. -/
structure EntryData (T : TileConfig P H s l) (K : RowConst) (Rc : RunConst)
    (A_pass C0 R η C_e : ℝ) (σ₀ : Torus3D H.L → Bool) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) : Prop where
  sites : EntrySites T R η C0 σ₀ st0 mass0
  ok : EntryOK K Rc T.t st0 mass0
  rows : RowsBefore T C_e (ofAcc T.t st0 mass0)

/-- Decay of the inverse from the metric bound. -/
lemma decay_of_metric {K : RowConst} {st : TileExecState P H T}
    (hL : 4 * (Nat.ceil (2 * K.b) + 2) + 2 < H.L) (hC : CoordOK K (msOf st))
    (hmet : MetricOK K.b st) : (msOf st).Decay K.g₀ K.g (2 * K.ν) := by
  have h := MassState.decay (msOf st) hL K.hc K.hc12 (fun i hi => (hC i hi).2.2) subset_rfl hmet
  have hν : 2 * K.ν = K.c / 48 := by unfold RowConst.ν; ring
  rw [hν]; exact h

/-- What holds at an unstopped prefix. -/
structure PrefixCore (T : TileConfig P H s l) (K : RowConst) (A_pass C0 C_e : ℝ)
    (σ₀ : Torus3D H.L → Bool) (ω : TileOmega P H T) (pre : Torus3D H.L → SiteData)
    (m0 : Torus3D H.L → ℝ) (b st : TileExecState P H T) : Prop where
  facts : PreFacts T A_pass σ₀ ω pre m0 st
  E_eq : st.curSt.E = b.curSt.E
  tel : RecTel b st
  stop : StopCaps st
  siteOK : ∀ v, (st.curSt.site v).kind ≠ .terminal →
    SiteOK P H s P.c_r P.C_r P.c_A P.C_A (C0 + 1 + P.C_A + 1) (st.savedSign v) (st.curSt.site v)
      (st.portMass v)
  coord : CoordOK K (msOf st)
  decay : (msOf st).Decay K.g₀ K.g (2 * K.ν)
  caps : RowCaps T (C_e + 1 + 2 + K.C_ρ) st
  step : RowStep K (msOf b) (msOf st) (editS b) T.Q_test ((1 / 4 : ℝ) * T.t ^ Freedman.sPar)
      ((1 / 4 : ℝ) * T.Hscale * T.t ^ (Freedman.kPar / 4)) (T.t ^ (T.rExp - P.d_col / 2))
      ((1 / 4 : ℝ) * T.t ^ Freedman.sPar)

/-- **The core facts at a state** from its structural facts and its telescoped records. The state is
an unstopped prefix of the run in the applications; no run occurs here. -/
theorem core_of_facts {K : RowConst} {Rc : RunConst} {A_pass C0 R η C_e : ℝ}
    (hT : TileFits T K Rc A_pass C0 R η) (hCe : 0 ≤ C_e) {σ₀ : Torus3D H.L → Bool}
    {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ}
    (hE : EntryData T K Rc A_pass C0 R η C_e σ₀ st0 mass0)
    (hmet0 : MetricOK K.b (initTileExecStateM T st0 mass0 σ₀)) {ω : TileOmega P H T}
    {st : TileExecState P H T}
    (hI0 : StInv T σ₀ ω (preSiteM T st0 mass0) (preMass st0 mass0) (initTileExecStateM T st0 mass0 σ₀))
    (h : PreFacts T A_pass σ₀ ω (preSiteM T st0 mass0) (preMass st0 mass0) st)
    (hE' : st.curSt.E = (initTileExecStateM T st0 mass0 σ₀).curSt.E)
    (hr : RecTel (initTileExecStateM T st0 mass0 σ₀) st) (hc : StopCaps st) (hmet : MetricOK K.b st) :
    PrefixCore T K A_pass C0 C_e σ₀ ω (preSiteM T st0 mass0) (preMass st0 mass0)
      (initTileExecStateM T st0 mass0 σ₀) st := by
  have hL3 : 3 ≤ H.L := by have := hT.L_big; omega
  have hC1 : 0 ≤ C0 + 1 := by linarith [hT.C0_nn]
  have hent := entryCoord_init hT.C0_nn hT.conv hE.sites
  have hbm : MatCore (initTileExecStateM T st0 mass0 σ₀) := matCore_init hL3 hE.ok σ₀
  have hb := isEntry_init T st0 mass0 σ₀
  have hsite := fun v hv => siteOK_of_stInv hT.coord hent h.sites v hv
  have hsite0 := fun v hv => siteOK_of_stInv hT.coord hent hI0 v hv
  have hCs := coordOK_state hT.rows hsite
  have hCb : CoordOK K (msOf (initTileExecStateM T st0 mass0 σ₀)) := coordOK_state hT.rows hsite0
  have hds := decay_of_metric hT.L_big hCs hmet
  have hdb := decay_of_metric hT.L_big hCb hmet0
  have hstep := rowStep_run hC1 hT.coord hent hT.rows hT.K0_test hb hbm h hE' hr hc
  exact ⟨h, hE', hr, hc, hsite, hCs, hds, caps_prefix (by linarith) hstep rfl hL3 hT.rows.t_eq
    hT.rows.N hT.buf hT.K0_test hT.tail (entryRows_init hL3 hE.ok σ₀ hT.convErr hE.rows) hbm h.mat
    hdb hds hCb hCs, hstep⟩

/-- The passive bounds at the entry of the trial. -/
lemma passive_init {K : RowConst} {Rc : RunConst} {A_pass C0 R η C_e : ℝ}
    (hT : TileFits T K Rc A_pass C0 R η) {σ₀ : Torus3D H.L → Bool}
    {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ}
    (hE : EntryData T K Rc A_pass C0 R η C_e σ₀ st0 mass0) :
    PassiveOn (passSet T st0) A_pass (initTileExecStateM T st0 mass0 σ₀) := by
  intro i hi j hj
  have h1 := entry_pass hE.ok hT.A_diag hT.A_pair (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2
  rw [fullG_init hE.ok σ₀]
  exact ⟨by linarith [h1.1, hT.A_ge], fun _ => by linarith [h1.2, hT.A_ge]⟩

/-- `C_pre` dominates the constants of the scalar fields. None involves `q`, `w` or a clock. -/
structure PreConst (P : ScaleParams) (K : RowConst) (t C0 C_e c₁ C_m C_pre : ℝ) : Prop where
  one : 1 ≤ C_pre
  c₁_pos : 0 < c₁
  Kc : K.c = c₁ * t
  Kb : K.b = C_m * t ^ (-1.03 : ℝ)
  aux : C0 + 1 + P.C_A + 1 ≤ C_pre
  rows : C_e + 1 + 2 + K.C_ρ ≤ C_pre
  tail₁ : 2 / c₁ ≤ C_pre
  tail₂ : 24 / c₁ ≤ C_pre
  metric : C_m ≤ C_pre

/-- **`TilePrestateCondK` from the core facts and the two comparison forms.** -/
theorem prestateK_of_forms {Kp : Finset (Torus3D H.L)} {K : RowConst} {Rc : RunConst} {A_pass C0 R η C_e c₁ C_m C_pre : ℝ}
    (hT : TileFits T K Rc A_pass C0 R η) (hP : PreConst P K T.t C0 C_e c₁ C_m C_pre)
    {σ₀ : Torus3D H.L → Bool} {ω : TileOmega P H T} {pre : Torus3D H.L → SiteData}
    {m0 : Torus3D H.L → ℝ} {b st : TileExecState P H T}
    (hent : EntryCoord T η (C0 + 1) σ₀ pre m0)
    (hslot : ∀ v ∈ T.slotList, (pre v).kind = .coupled → T.allAux = false ∧ (pre v).pending = false)
    (h : PrefixCore T K A_pass C0 C_e σ₀ ω pre m0 b st)
    (hpassK : PassiveOn Kp A_pass st)
    (hdiam : ∀ i ∈ T.K_0, ∀ j ∈ T.K_0,
      (ResetGeom.torusLinfDist H.L i j : ℝ) ≤ T.C_tile * T.t ^ (-7 : ℝ))
    (hQ0 : ∀ x ∈ T.Q_tile, ∀ y : Torus3D H.L, y ∉ T.Q_0 →
      T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L x y : ℝ))
    (hvol : (H.L : ℝ) ^ 3 / C_pre + (T.K_0.card : ℝ) ≤ (b.curSt.activeSet.card : ℝ))
    (hbroad : ∀ f : PortIdx T → ℂ,
      (1 / 2 : ℝ) * ∑ u : PortIdx T, ∑ v : PortIdx T,
        tilePortP T st u * tilePortP T st v * TrialUpdates.entryF (tilePortT T st) u v *
          ‖f u - f v‖ ^ 2 ≤
        C_pre * (Traces.cInner f (localPortEnergyGram T.Q_0 (H.clock 0) T.t *ᵥ f)).re)
    (hsharp :
      let Ω := {i : Torus3D H.L // i ∈ st.curSt.activeSet}
      let b2 : Ω ⊕ Ω → ℝ := fun p => match p with
        | .inl i => if i.1 ∈ st.remSlots then P.w else 0
        | .inr i => if i.1 ∈ st.remSlots then P.q else st.portMass i.1
      let p_site : Ω → ℝ := fun i => TrialUpdates.pSite (st.curSt.site i.1).rExact (tileSiteA T st i.1)
      let P2 : Ω ⊕ Ω → ℝ := fun p => Real.sqrt (b2 p) * p_site (Sum.elim id id p)
      let F2 : Ω ⊕ Ω → Ω ⊕ Ω → ℝ := fun u v =>
        Real.sqrt (b2 u) * Real.sqrt (b2 v) * ‖tilePhysH T st (Sum.elim id id u).1 (Sum.elim id id v).1‖ ^ 2
      let A2 : Ω ⊕ Ω → Ω ⊕ Ω → ℝ := fun u v => P2 u * F2 u v * P2 v
      ∀ z : Ω ⊕ Ω → ℂ, ∑ a : Ω ⊕ Ω, z a = 0 →
        let z_push : Torus3D H.L → ℂ := fun x =>
          if hx : x ∈ st.curSt.activeSet then z (.inl ⟨x, hx⟩) + z (.inr ⟨x, hx⟩) else 0
        ∃ X_z : ℝ,
          (∀ f : Ω ⊕ Ω → ℝ,
            2 * (∑ a : Ω ⊕ Ω, (z a).re * f a) - Replay.dirichletForm A2 f ≤ X_z) ∧
          X_z ≤ (1 + C_pre * T.t ^ Freedman.kPar) *
              (∑ a : Ω ⊕ Ω, if P2 a = 0 then 0 else (P2 a)⁻¹ ^ 2 * ‖z a‖ ^ 2) +
            C_pre * T.t * TrialUpdates.torusInvLap H.L z_push) :
    TilePrestateCondK P H T Kp A_pass C_pre st := by
  have ht := T.t_pos
  have hC1 : 0 ≤ C0 + 1 := by linarith [hT.C0_nn]
  have hk : ∀ i ∈ st.curSt.activeSet, (st.curSt.site i).kind ≠ .terminal := fun i hi =>
    MassState.mem_act.1 (show i ∈ (msOf st).act from hi)
  have hready := stepReady_of hT.A_ge hC1 hT.coord hT.tile hent hslot h.facts.sites h.facts.mat
    h.facts.passive
  have hta : 0 ≤ T.t ^ Freedman.aStarPar := Real.rpow_nonneg ht.le _
  have hH : 0 ≤ T.Hscale := Real.rpow_nonneg ht.le _
  have hM0 : 0 ≤ T.M0 := Real.rpow_nonneg ht.le _
  have hC := hP.rows
  refine
    { hC_ge1 := hP.one
      hA_ge1 := hT.A_ge
      hHG := h.facts.mat.inv
      hGsym := h.facts.mat.symm
      hsqA := h.facts.mat.sqA
      hpm_rem := fun i hi ha => hready.mass_rem i hi ha
      hpm_act := fun i hi => ⟨(h.siteOK i (hk i hi)).mass_lo, (h.siteOK i (hk i hi)).mass_hi⟩
      hpm_term := h.facts.mat.mass_term
      hrem_sub_Q0 := fun i hi => T.htest_sub_Q0 (T.hslots_sub_test
        (List.mem_toFinset.mpr (h.facts.sites.1.rem_sub i hi)))
      hallAux_kind := fun hall i hi ha => ?_
      hr_bounds := fun i hi => ⟨(h.siteOK i (hk i hi)).r_lo, (h.siteOK i (hk i hi)).r_hi⟩
      hA_bounds := fun i hi => ⟨(h.siteOK i (hk i hi)).A_lo, (h.siteOK i (hk i hi)).A_hi⟩
      hell_bounds := fun i hi hx => (h.siteOK i (hk i hi)).ell_bounds hx
      hcoup_cons := fun i hi hx =>
        ⟨(h.siteOK i (hk i hi)).cons hx, (h.siteOK i (hk i hi)).rep hx⟩
      hclock_rem := fun i hi hx =>
        (rem_untouched hent h.facts.sites hi (by rw [hx]; decide)).2.2
      hclock_act := fun i hi => (h.siteOK i (hk i hi)).clock
      haux_saved := fun i hi hx hp => ((h.siteOK i (hk i hi)).aux hx hp).trans
        (mul_le_mul_of_nonneg_right hP.aux (Real.sqrt_nonneg _))
      hK0_diam := hdiam
      hactive_vol := ?_
      hW_decay := fun i hi j hj => (h.caps.W i hi j hj).trans hC
      hU_cap := fun i hi => (h.caps.U i hi).trans (mul_le_mul_of_nonneg_right hC hta)
      hH_cap := fun i hi => (h.caps.H4 i hi).trans (mul_le_mul_of_nonneg_right hC hH)
      hS_test := h.caps.S_test
      hS_strip := fun i hi hq hx =>
        (h.caps.S_strip i hi hq hx).trans (mul_le_mul_of_nonneg_right hC hM0)
      hG_pass_unw := fun i hi j hj => (hpassK i hi j hj).1
      hG_pass_wtd := fun i hi j hj ha => (hpassK i hi j hj).2 ha
      hG_pass_im := fun i hi => (Complex.im_le_norm _).trans (hpassK i hi i hi).1
      hG_exp := exp_tail h.facts.mat hP.c₁_pos hP.Kc hP.Kb h.decay hP.tail₁ hP.tail₂ hP.metric
      hQ0_buffer := hQ0
      hBroad_local := hbroad
      hSharp_full := hsharp
      hmarks_alarm := h.facts.noAlarm }
  · have h1 := hready.allAux hall i hi
    cases hx : (st.curSt.site i).kind with
    | terminal => exact absurd hx (hk i ha)
    | coupled => exact absurd hx h1
    | auxiliary => rfl
  · have hsub : b.curSt.activeSet ⊆ st.curSt.activeSet ∪ T.K_0 := by
      intro v hv
      by_cases hvK : v ∈ T.K_0
      · exact Finset.mem_union_right _ hvK
      · have h2 := (h.step.off v (fun h' => hvK (Finset.mem_inter.mp h').1)).1
        exact Finset.mem_union_left _ ((MassState.act_iff_of_core h2).2 hv)
    have h3 : (b.curSt.activeSet.card : ℝ) ≤ st.curSt.activeSet.card + T.K_0.card := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    linarith

end

end Anderson3D.OrdinaryTile.GapAPre
