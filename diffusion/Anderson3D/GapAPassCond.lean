import Anderson3D.GapAPassRun

/-!
# Part A: the prestate condition over a passive set, with the sharp comparison on existing ports

The field `hSharp_full` of `TilePrestateCondK` (taken over from `TilePrestateCond`) ranges over all
neutral vectors on the two-port set of the active sites. A site outside `remSlots` has only one port:
its first port has weight `0`, and on it the dual functional has no upper bound. `TilePrestateCondKS`
asks for the comparison only for vectors that vanish on ports of weight `0`. All other fields are
those of `TilePrestateCondK`.
-/

namespace Anderson3D.OrdinaryTile

open scoped BigOperators Matrix
open Anderson3D
open Anderson3D.StageState
open AndersonTools

noncomputable section

/-- `TilePrestateCondK` with the sharp two-port comparison on existing ports only. -/
structure TilePrestateCondKS (P : ScaleParams) (H : HorizonConfig P) {s l : ℕ}
    (T : TileConfig P H s l) (K : Finset (Torus3D H.L)) (A_pass C_pre : ℝ) (st : TileExecState P H T) : Prop where
  hC_ge1 : 1 ≤ C_pre
  hA_ge1 : 1 ≤ A_pass
  hHG : tilePhysOp T st * st.fullG = 1
  hGsym : st.fullGᵀ = st.fullG
  hsqA : ∀ i ∈ st.curSt.activeSet, st.sqrtA i * st.sqrtA i = tileSiteA T st i
  hpm_rem : ∀ i ∈ st.remSlots, i ∈ st.curSt.activeSet → st.portMass i = 1
  hpm_act : ∀ i ∈ st.curSt.activeSet, P.q ≤ st.portMass i ∧ st.portMass i ≤ 1
  hpm_term : ∀ i, i ∉ st.curSt.activeSet → st.portMass i = 0
  hrem_sub_Q0 : ∀ i ∈ st.remSlots, i ∈ T.Q_0
  hallAux_kind : T.allAux = true → ∀ i ∈ st.remSlots, i ∈ st.curSt.activeSet → (st.curSt.site i).kind = .auxiliary
  hr_bounds : ∀ i ∈ st.curSt.activeSet, P.c_r ≤ (st.curSt.site i).rExact.im ∧ ‖(st.curSt.site i).rExact‖ ≤ P.C_r
  hA_bounds : ∀ i ∈ st.curSt.activeSet, P.c_A ≤ ‖tileSiteA T st i‖ ∧ ‖tileSiteA T st i‖ ≤ P.C_A
  hell_bounds : ∀ i ∈ st.curSt.activeSet, (st.curSt.site i).kind = .auxiliary →
    P.c_A ≤ (st.curSt.site i).ℓ ∧ (st.curSt.site i).ℓ ≤ P.C_A
  hcoup_cons : ∀ i ∈ st.curSt.activeSet, (st.curSt.site i).kind = .coupled →
    (st.curSt.site i).a ^ 2 + st.portMass i * T.t = Replay.lambdaSq P.σ P.q H.m ∧
    (st.curSt.site i).a = Replay.reportVal P.σ P.q H.m (st.curSt.site i).clockIdx (Anderson3D.signVal (st.savedSign i))
  hclock_rem : ∀ i ∈ st.remSlots, (st.curSt.site i).kind = .coupled → (st.curSt.site i).clockIdx = s
  hclock_act : ∀ i ∈ st.curSt.activeSet,
    (st.curSt.site i).clockIdx = s ∨ (st.curSt.site i).clockIdx = s + 1
  haux_saved : ∀ i ∈ st.curSt.activeSet, (st.curSt.site i).kind = .auxiliary →
    (st.curSt.site i).pending = false →
    |(st.curSt.site i).a - Replay.reportVal P.σ P.q H.m (st.curSt.site i).clockIdx (Anderson3D.signVal (st.savedSign i))| ≤
      C_pre * Real.sqrt T.t
  hK0_diam : ∀ i ∈ T.K_0, ∀ j ∈ T.K_0,
    (ResetGeom.torusLinfDist H.L i j : ℝ) ≤ T.C_tile * T.t ^ (-7 : ℝ)
  hactive_vol : (H.L : ℝ) ^ 3 / C_pre ≤ (st.curSt.activeSet.card : ℝ)
  hW_decay : ∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet,
    torusSpatialWeight H.L i j * ‖tilePhysW T st i j‖ ≤ C_pre
  hU_cap : ∀ i ∈ st.curSt.activeSet, ‖tileDiagU T st i‖ ≤ C_pre * T.t ^ Freedman.aStarPar
  hH_cap : ∀ i ∈ st.curSt.activeSet, TrialUpdates.rowFourthSumH (tilePhysH T st) i ≤ C_pre * T.Hscale
  hS_test : ∀ i ∈ T.Q_test, i ∈ st.curSt.activeSet →
    TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i ≤ T.Mcap
  hS_strip : ∀ i ∈ st.curSt.activeSet, i ∉ T.Q_test →
    (∃ x ∈ T.Q_test, (ResetGeom.torusLinfDist H.L i x : ℝ) ≤ T.t ^ (-3 : ℝ)) →
    TrialUpdates.weightedDefectS (tilePhysH T st) (tileDiagU T st) i ≤ C_pre * T.M0
  hG_pass_unw : ∀ i ∈ K, ∀ j ∈ K, ‖st.fullG i j‖ ≤ 2 * A_pass
  hG_pass_wtd : ∀ i ∈ K, ∀ j ∈ K, (i ∈ st.curSt.activeSet ∨ j ∈ st.curSt.activeSet) →
    torusSpatialWeight H.L i j * ‖st.fullG i j‖ ≤ 2 * A_pass
  hG_pass_im : ∀ i ∈ K, (st.fullG i i).im ≤ 2 * A_pass
  hG_exp : ∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet,
    ‖st.fullG i j‖ ≤ (C_pre / T.t) *
      Real.exp (-(T.t / C_pre) * max 0 ((ResetGeom.torusL1Dist H.L i j : ℝ) / 2 - C_pre * T.t ^ (-1.03 : ℝ)))
  hQ0_buffer : ∀ x ∈ T.Q_tile, ∀ y : Torus3D H.L, y ∉ T.Q_0 → T.t ^ (-5 : ℝ) ≤ (ResetGeom.torusL1Dist H.L x y : ℝ)
  hBroad_local : ∀ f : PortIdx T → ℂ,
    (1 / 2 : ℝ) * ∑ u : PortIdx T, ∑ v : PortIdx T,
      tilePortP T st u * tilePortP T st v * TrialUpdates.entryF (tilePortT T st) u v * ‖f u - f v‖ ^ 2 ≤
      C_pre * (Traces.cInner f (localPortEnergyGram T.Q_0 (H.clock 0) T.t *ᵥ f)).re
  hSharp_full :
    let Ω := {i : Torus3D H.L // i ∈ st.curSt.activeSet}
    let b2 : Ω ⊕ Ω → ℝ := fun p => match p with
      | .inl i => if i.1 ∈ st.remSlots then P.w else 0
      | .inr i => if i.1 ∈ st.remSlots then P.q else st.portMass i.1
    let p_site : Ω → ℝ := fun i => TrialUpdates.pSite (st.curSt.site i.1).rExact (tileSiteA T st i.1)
    let P2 : Ω ⊕ Ω → ℝ := fun p => Real.sqrt (b2 p) * p_site (Sum.elim id id p)
    let F2 : Ω ⊕ Ω → Ω ⊕ Ω → ℝ := fun u v =>
      Real.sqrt (b2 u) * Real.sqrt (b2 v) * ‖tilePhysH T st (Sum.elim id id u).1 (Sum.elim id id v).1‖ ^ 2
    let A2 : Ω ⊕ Ω → Ω ⊕ Ω → ℝ := fun u v => P2 u * F2 u v * P2 v
    ∀ z : Ω ⊕ Ω → ℂ, (∀ a, P2 a = 0 → z a = 0) → ∑ a : Ω ⊕ Ω, z a = 0 →
      let z_push : Torus3D H.L → ℂ := fun x =>
        if hx : x ∈ st.curSt.activeSet then z (.inl ⟨x, hx⟩) + z (.inr ⟨x, hx⟩) else 0
      ∃ X_z : ℝ,
        (∀ f : Ω ⊕ Ω → ℝ,
          2 * (∑ a : Ω ⊕ Ω, (z a).re * f a) - Replay.dirichletForm A2 f ≤ X_z) ∧
        X_z ≤ (1 + C_pre * T.t ^ Freedman.kPar) *
            (∑ a : Ω ⊕ Ω, if P2 a = 0 then 0 else (P2 a)⁻¹ ^ 2 * ‖z a‖ ^ 2) +
          C_pre * T.t * TrialUpdates.torusInvLap H.L z_push
  hmarks_alarm : st.spatialAlarm = false

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}
  {K K' : Finset (Torus3D H.L)} {A_pass C_pre : ℝ} {st : TileExecState P H T}

/-- The condition with all neutral vectors implies the one on existing ports. -/
theorem TilePrestateCondK.toKS (h : TilePrestateCondK P H T K A_pass C_pre st) :
    TilePrestateCondKS P H T K A_pass C_pre st where
  hC_ge1 := h.hC_ge1
  hA_ge1 := h.hA_ge1
  hHG := h.hHG
  hGsym := h.hGsym
  hsqA := h.hsqA
  hpm_rem := h.hpm_rem
  hpm_act := h.hpm_act
  hpm_term := h.hpm_term
  hrem_sub_Q0 := h.hrem_sub_Q0
  hallAux_kind := h.hallAux_kind
  hr_bounds := h.hr_bounds
  hA_bounds := h.hA_bounds
  hell_bounds := h.hell_bounds
  hcoup_cons := h.hcoup_cons
  hclock_rem := h.hclock_rem
  hclock_act := h.hclock_act
  haux_saved := h.haux_saved
  hK0_diam := h.hK0_diam
  hactive_vol := h.hactive_vol
  hW_decay := h.hW_decay
  hU_cap := h.hU_cap
  hH_cap := h.hH_cap
  hS_test := h.hS_test
  hS_strip := h.hS_strip
  hG_exp := h.hG_exp
  hQ0_buffer := h.hQ0_buffer
  hBroad_local := h.hBroad_local
  hmarks_alarm := h.hmarks_alarm
  hG_pass_unw := h.hG_pass_unw
  hG_pass_wtd := h.hG_pass_wtd
  hG_pass_im := h.hG_pass_im
  hSharp_full := fun z _ hz => h.hSharp_full z hz

/-- A smaller passive set gives a weaker condition. -/
theorem TilePrestateCondKS.mono (hK : K' ⊆ K) (h : TilePrestateCondKS P H T K A_pass C_pre st) :
    TilePrestateCondKS P H T K' A_pass C_pre st where
  hC_ge1 := h.hC_ge1
  hA_ge1 := h.hA_ge1
  hHG := h.hHG
  hGsym := h.hGsym
  hsqA := h.hsqA
  hpm_rem := h.hpm_rem
  hpm_act := h.hpm_act
  hpm_term := h.hpm_term
  hrem_sub_Q0 := h.hrem_sub_Q0
  hallAux_kind := h.hallAux_kind
  hr_bounds := h.hr_bounds
  hA_bounds := h.hA_bounds
  hell_bounds := h.hell_bounds
  hcoup_cons := h.hcoup_cons
  hclock_rem := h.hclock_rem
  hclock_act := h.hclock_act
  haux_saved := h.haux_saved
  hK0_diam := h.hK0_diam
  hactive_vol := h.hactive_vol
  hW_decay := h.hW_decay
  hU_cap := h.hU_cap
  hH_cap := h.hH_cap
  hS_test := h.hS_test
  hS_strip := h.hS_strip
  hG_exp := h.hG_exp
  hQ0_buffer := h.hQ0_buffer
  hBroad_local := h.hBroad_local
  hmarks_alarm := h.hmarks_alarm
  hG_pass_unw := fun i hi j hj => h.hG_pass_unw i (hK hi) j (hK hj)
  hG_pass_wtd := fun i hi j hj => h.hG_pass_wtd i (hK hi) j (hK hj)
  hG_pass_im := fun i hi => h.hG_pass_im i (hK hi)
  hSharp_full := h.hSharp_full

end

end Anderson3D.OrdinaryTile
