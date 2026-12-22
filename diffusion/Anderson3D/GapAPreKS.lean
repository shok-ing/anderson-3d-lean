import Anderson3D.GapAPrePath
import Anderson3D.GapCObstruction

/-!
# Part A, prefix legality: the corrected condition at a good prefix

`prestateKS_of_forms`: `TilePrestateCondKS` from the core facts, the comparison with the local Gram
matrix and `SharpFull`.

`prestateKS_prefix`: the whole condition, and `BroadN`, at one good prefix of a trial of the run over
`passSet T st0`, for an arbitrary sample. The form records enter as the hypothesis `EnergyRecords` in
two places: at the entry of the trial and at the prefix.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators Matrix
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.GapALegalForm Anderson3D.GapAJoin Anderson3D.GapAL Anderson3D.GapA.Exec
open AndersonTools TrialUpdates

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- **`TilePrestateCondKS` from the core facts and the two comparison forms.** -/
theorem prestateKS_of_forms {Kp : Finset (Torus3D H.L)} {K : RowConst} {Rc : RunConst}
    {A_pass C0 R η C_e c₁ C_m C_pre : ℝ}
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
    (hbroad : BroadG T C_pre st)
    (hsharp : SharpFull T C_pre st) :
    TilePrestateCondKS P H T Kp A_pass C_pre st := by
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
      hBroad_local := broadG_field hbroad le_rfl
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

/-- Geometry of a tile used by the condition. -/
structure TileGeom (T : TileConfig P H s l) : Prop where
  diam : ∀ i ∈ T.K_0, ∀ j ∈ T.K_0,
    (ResetGeom.torusLinfDist H.L i j : ℝ) ≤ T.C_tile * T.t ^ (-7 : ℝ)
  buf : ∀ x ∈ T.Q_tile, ∀ y : Torus3D H.L, y ∉ T.Q_0 →
    T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L x y : ℝ)

/-- `C_pre` dominates the constants of the two comparison forms. -/
structure FormConst (P : ScaleParams) (C_pre : ℝ) : Prop where
  broad : 4 * cBroad P + 1 ≤ C_pre
  broadN : cBroad P + 1 ≤ C_pre
  eleven : 11 ≤ C_pre
  sharp : 2 * P.C_sharp ≤ C_pre

/-- Total relative error of the form records, small against the clock. -/
structure FormSmall (T : TileConfig P H s l) (εp ε_L : ℝ) : Prop where
  nn : 0 ≤ ε_L
  half : ε_L ≤ 1 / 2
  t : ε_L ≤ T.t ^ Freedman.kPar
  εp_nn : 0 ≤ εp
  εp_t : εp ≤ T.t ^ Freedman.kPar

/-- **The whole condition at one good prefix.** -/
theorem prestateKS_prefix {K : RowConst} {Rc : RunConst} {A_pass C0 R η C_e c₁ C_m C_pre : ℝ}
    (hT : TileFits T K Rc A_pass C0 R η) (hCe : 0 ≤ C_e) (hP : PreConst P K T.t C0 C_e c₁ C_m C_pre)
    (hF : FormConst P C_pre) (hG : TileGeom T) {σ₀ : Torus3D H.L → Bool}
    {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ}
    (hE : EntryData T K Rc A_pass C0 R η C_e σ₀ st0 mass0)
    (h2 : ∀ x ∈ st0.activeSet, mass0 x = 1 ∨ mass0 x = P.q)
    (hslot : ∀ v ∈ T.slotList, (preSiteM T st0 mass0 v).kind = .coupled →
      T.allAux = false ∧ (preSiteM T st0 mass0 v).pending = false)
    (hvol : (H.L : ℝ) ^ 3 / C_pre + (T.K_0.card : ℝ) ≤ (st0.activeSet.card : ℝ))
    (hmet0 : MetricOK K.b (initTileExecStateM T st0 mass0 σ₀)) (ω : TileOmega P H T) (k : ℕ)
    (hk : k ≤ T.numSlots)
    (hgood : prefixGood T (fun j => runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass j ω) k)
    (hmet : MetricOK K.b (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass k ω))
    {hz : Torus3D H.L → Bool} {st_in : GlobalStageState H.L} {ηp εp ε_L : ℝ} {n₀ n : ℕ}
    {M₀ Ms : ℕ → MassState H.L}
    (hr0 : Reached T (initTileExecStateM T st0 mass0 σ₀) hz st_in n₀ M₀ ηp εp)
    (hr : Reached T (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass k ω) hz st_in n Ms ηp εp)
    (hR0 : EnergyRecords P st_in n₀ M₀ P.C_broad ((P.c_r / P.C_A) ^ 2) ε_L)
    (hR : EnergyRecords P st_in n Ms P.C_broad ((P.c_r / P.C_A) ^ 2) ε_L)
    (hsm : FormSmall T εp ε_L) :
    TilePrestateCondKS P H T (passSet T st0) A_pass C_pre
        (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass k ω) ∧
      BroadN T C_pre (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass k ω) := by
  obtain ⟨hstop, hLN⟩ := hgood
  have hL3 : 3 ≤ H.L := by have := hT.L_big; omega
  have hent := entryCoord_init hT.C0_nn hT.conv hE.sites
  have hne : st_in.activeSet.Nonempty := GapC.legal_activeSet_nonempty hr.legal
  have hstop0 := runTilePrefixK_unstopped_of_le T st0 mass0 σ₀ A_pass ω (Nat.zero_le k) hstop
  have hc0 := (coreK_prefix hT hCe hE hmet0 ω 0 (Nat.zero_le _) hstop0 hmet0).1
  obtain ⟨hc, hform⟩ := coreK_prefix hT hCe hE hmet0 ω k hk hstop hmet
  have hp0 := portFacts_of_core hc0 hE.sites h2
  have hp := portFacts_of_core hc hE.sites h2
  have hN0 := broadN_at hL3 hr0 hp0 hne hR0 hsm.nn (by linarith [hsm.half])
  have hS := sharpFull_at hL3 hr hp hne hR hsm.nn hsm.half hsm.εp_nn hsm.t hsm.εp_t hF.eleven hF.sharp
  have hpassK := runTilePrefixK_passive T st0 mass0 σ₀ A_pass ω (passive_init hT hE) k hstop
  have hG0 := broadG_prefix (broadG_of_broadN (cBroad_nn P) hN0) hform hc.stop
  refine ⟨prestateKS_of_forms hT hP hent hslot hc hpassK hG.diam hG.buf ?_
      (fun f => (hG0 f).trans (mul_le_mul_of_nonneg_right hF.broad (gramE_nonneg T f))) hS,
    BroadN.mono (broadN_prefix hN0 hform (hLN k le_rfl)) hF.broadN⟩
  rw [init_act]; exact hvol

end

end Anderson3D.OrdinaryTile.GapAPre
