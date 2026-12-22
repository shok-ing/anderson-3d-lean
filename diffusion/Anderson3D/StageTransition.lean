import Anderson3D.StageState
import Anderson3D.SweepAndReset
import Anderson3D.AdaptiveHeatClearing

/-!
# Anderson3D Single-Stage Transition `s → s + 1` & Simultaneous Heat Commit (`M4`)

Formalization of the end of a stage:
* the simultaneous commit of the cleared components
* the composition of sweep, reset, clearing, commit and second reset (Section 10 of the spectral paper)
* snapshot components and anchors

Builds the complete single-stage transition `s → s + 1` (`StageState.StageTransitionOutput`),
parameterized directly on `StageState.OrdinaryTileOutcome H.L` (via `SweepReset.TileSweepRecord`),
`StageState.HeatBoxInput H.L`, and `StageState.HeatClearingSuccessBounds H.L`, so that M5
(`Anderson3D.MultiscaleInduction`) can apply M4 to the output of M1 directly.

Contains no `sorry`, no extra hypotheses, no custom axioms.
-/

namespace Anderson3D.StageTrans

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open Anderson3D.SweepReset
open Anderson3D.AdaptiveHeat
open AndersonTools

noncomputable section

/-!
================================================================================
## Section 1: Preliminary Sweep + First Reset & Non-Clearing Transition

================================================================================
-/

section PrelimSweepAndFirstReset

/-- Elementary union cell-count bound for aggregating two cut sets. -/
lemma cellCount_union_le (C₁ C₂ : Finset ℝ) :
    Replay.cellCount (C₁ ∪ C₂) ≤ Replay.cellCount C₁ + C₂.card := by
  unfold Replay.cellCount
  have h := Finset.card_union_le C₁ C₂
  omega

/-- **Preliminary Sweep + First Reset Cut-Cell Count Bound**:
Aggregates prior cuts `prevCuts`, pre-query tile cuts across `tiles`, preliminary reset cuts across
`resetLayers`, and terminal-block poles `termPoles` via `SweepReset.stage_cuts_cellCount_le`. -/
theorem prelimSweep_cellCount_le {ι₁ ι₂ : Type*}
    (prevCuts termPoles : Finset ℝ)
    (tiles : Finset ι₁) (tileCuts : ι₁ → Finset ℝ) (B_tile : ℕ)
    (resetLayers : Finset ι₂) (resetCuts : ι₂ → Finset ℝ) (B_reset : ℕ)
    {B_prev B_poles : ℕ}
    (hprev : prevCuts.card ≤ B_prev)
    (htiles : ∀ a ∈ tiles, (tileCuts a).card ≤ B_tile)
    (hreset : ∀ b ∈ resetLayers, (resetCuts b).card ≤ B_reset)
    (hpoles : termPoles.card ≤ B_poles) :
    let allCuts : Finset ℝ :=
      prevCuts ∪ tiles.biUnion tileCuts ∪ resetLayers.biUnion resetCuts ∪ termPoles
    Replay.cellCount allCuts ≤ 1 + B_prev + tiles.card * B_tile + resetLayers.card * B_reset + B_poles := by
  intro allCuts
  have h1 := SweepReset.stage_cuts_cellCount_le tiles tileCuts B_tile htiles
  have h2 := SweepReset.stage_cuts_cellCount_le resetLayers resetCuts B_reset hreset
  unfold Replay.cellCount at h1 h2 ⊢
  dsimp only [allCuts]
  have hu1 := Finset.card_union_le (prevCuts ∪ tiles.biUnion tileCuts ∪ resetLayers.biUnion resetCuts) termPoles
  have hu2 := Finset.card_union_le (prevCuts ∪ tiles.biUnion tileCuts) (resetLayers.biUnion resetCuts)
  have hu3 := Finset.card_union_le prevCuts (tiles.biUnion tileCuts)
  omega

/-- **Preliminary Sweep Summation + First Reset Legality**:
Given a legal stage-`s` state `st_in`, concrete `TileSweepRecord` outcomes wrapping
`StageState.OrdinaryTileOutcome H.L` across the `P.Nc` colors, and the post-sweep pre-reset state
`st_sweep` at stage `s + 1` (clock `t' = H.clock (s + 1)`), invokes `SweepReset.full_Nc_color_sweep_summation`
+ `SweepReset.postReset_legalStageBoundary` to prove ALL 6 clauses of `LegalStageBoundary` for
`st_pre1 = SweepReset.updateActiveR st_sweep (r_sweep + z₁) rStored₁` while retaining sharp-form slack `D_pre1`. -/
theorem prelimSweep_and_firstReset_legal (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool) {s : ℕ} (hs_lt : s < H.m)
    (st_in st_sweep : GlobalStageState H.L) (hleg_in : LegalStageBoundary P H η st_in) (hs_in : st_in.stage = s)
    {ι : Type*} [DecidableEq ι] (nearTiles : Finset ι) (tileRec : ι → TileSweepRecord P H 0 st_in.t)
    {M_ov U_end H_end W_end C_conv δ_tail : ℝ} (hcard : (nearTiles.card : ℝ) ≤ M_ov)
    (S_col : ℕ → ℝ) (hS0 : S_col 0 ≤ st_in.t ^ colorDefectExp P 0)
    (hS_step : ∀ l < P.Nc, S_col l ≤ st_in.t ^ colorDefectExp P l → S_col (l + 1) ≤ st_in.t ^ colorDefectExp P (l + 1))
    (hU_tot : U_end ≤ 0 + (∑ a ∈ nearTiles, (tileRec a).lagInc) + C_conv * st_in.t + δ_tail)
    (hH_tot : H_end ≤ (3 / 4 : ℝ) * st_in.t ^ (1 + Freedman.deltaPar) + (∑ a ∈ nearTiles, (tileRec a).fourthInc) + C_conv * st_in.t ^ (2 : ℕ) + δ_tail)
    (hW_tot : W_end ≤ P.C_sp + (∑ a ∈ nearTiles, (tileRec a).spatialInc) + C_conv * st_in.t + δ_tail)
    (hU_conv_tail : C_conv * st_in.t + δ_tail ≤ st_in.t ^ Freedman.sPar)
    (hH_conv_tail : C_conv * st_in.t ^ (2 : ℕ) + δ_tail ≤ st_in.t ^ (1 + Freedman.deltaPar) * st_in.t ^ (Freedman.kPar / 4))
    (hstage_sw : st_sweep.stage = s + 1) (ht_sw : st_sweep.t = H.clock (s + 1)) (ht0_sw : st_sweep.t0 = H.clock 0) (hE_sw : st_sweep.E ∈ Set.Ioo P.u P.v)
    (hterm_sw : ∀ i ∈ st_sweep.terminalSet, (st_sweep.site i).a = P.σ * Anderson3D.signVal (η i))
    (hcoupled_sw : ∀ i ∈ st_sweep.activeSet, (st_sweep.site i).kind = .coupled → (st_sweep.site i).a ^ 2 + st_sweep.t = Replay.lambdaSq P.σ P.q H.m)
    (hend_sw : st_sweep.stage = H.m → st_sweep.pendingSet = ∅ → ∀ i ∈ st_sweep.activeSet, (st_sweep.site i).kind = .coupled ∧ (st_sweep.site i).a = P.σ * Anderson3D.signVal (η i))
    (hell_sw : ∀ i ∈ st_sweep.activeSet, P.c_ell ≤ (st_sweep.site i).ℓ ∧ (st_sweep.site i).ℓ ≤ P.C_ell)
    (ha_sw : ∀ i ∈ st_sweep.activeSet, |(st_sweep.site i).a| ≤ P.M_aux)
    (hmetric_sw : ∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 - P.C_met * st_sweep.t ^ (-(103 / 100 : ℝ)) ≤ ResetGeom.collapsedDist H.L st_sweep.terminalSet x y)
    (hfrac_sw : H.L ^ 3 ≤ 2 * st_sweep.activeSet.card) (hTT_sw : IsUnit (termBlockReal st_sweep).det)
    (z₁ rStored₁ : {i // i ∈ st_sweep.activeSet} → ℂ)
    {c_r_pre C_r_pre A_min M_A M_A' M_G M_diag ρ_pre H_pre C_sp_pre c_broad_pre C_broad_pre D_sharp_pre C_sharp_pre D_pre1 C_s_pre1 θ₁ ψ₁ : ℝ}
    (hcr_pos : 0 < c_r_pre) (hcr_le : c_r_pre ≤ C_r_pre) (hcr12 : st_sweep.t * (c_r_pre / 2) ≤ 12)
    (hAmin : 0 < A_min) (hMA : 0 ≤ M_A) (hMA' : 0 ≤ M_A') (hMG : 0 ≤ M_G) (hMdiag : 0 ≤ M_diag)
    (hHpre : 0 ≤ H_pre) (hCsp_pre : 0 ≤ C_sp_pre) (hcb_pre : 0 < c_broad_pre)
    (hθ0 : 0 ≤ θ₁) (hθ4 : θ₁ / c_r_pre ≤ 1 / 4) (hψ0 : 0 ≤ ψ₁) (hz₁ : ‖z₁‖ ≤ θ₁)
    (hBP₁ : ResetGeom.ResetParams.weightedBPlus st_sweep.activeF st_sweep.t z₁ ≤ ψ₁)
    (hU_zero₁ : let r_sw : {i // i ∈ st_sweep.activeSet} → ℂ := fun i => (st_sweep.site i.1).rExact
      (stageResetParams st_sweep (ht_sw ▸ H.clock_pos (s + 1)) (fun i hi => lt_of_lt_of_le P.hcell_pos (hell_sw i hi).1) hTT_sw).siteU (r_sw + z₁) = 0)
    (hstored₁ : ∀ i : {x // x ∈ st_sweep.activeSet}, ‖rStored₁ i - ((st_sweep.site i.1).rExact + z₁ i)‖ ≤ st_sweep.t ^ (5000 : ℕ))
    (hr_pre : ∀ i ∈ st_sweep.activeSet, c_r_pre ≤ (st_sweep.site i).rExact.im ∧ (st_sweep.site i).rExact.im ≤ C_r_pre ∧ ‖(st_sweep.site i).rExact‖ ≤ C_r_pre)
    (hA_pre : ∀ i ∈ st_sweep.activeSet, A_min ≤ ‖st_sweep.siteA i‖ ∧ ‖st_sweep.siteA i‖ ≤ M_A ∧ ‖st_sweep.siteA i - 1‖ ≤ 1 / 3 - (2 * P.M_aux + 2 * st_sweep.t * C_r_pre + st_sweep.t * θ₁) * θ₁)
    (hGdiag : ∀ i ∈ st_sweep.activeSet, ‖st_sweep.fullRes i i‖ ≤ M_G)
    (hr_margin : P.c_r ≤ c_r_pre - θ₁ ∧ C_r_pre + θ₁ ≤ P.C_r)
    (hA_margin : let L_A := 2 * P.M_aux + 2 * st_sweep.t * C_r_pre + st_sweep.t * θ₁
      L_A * θ₁ ≤ A_min / 2 ∧ P.c_A ≤ A_min - L_A * θ₁ ∧ M_A + L_A * θ₁ ≤ M_A' ∧ M_A' ≤ P.C_A)
    (hκ_post : ∀ i : {x // x ∈ st_sweep.activeSet}, (st_sweep.site i.1).kind = .coupled →
      let κ := ((st_sweep.site i.1).a : ℂ) + ((st_sweep.site i.1).rExact + z₁ i)⁻¹; P.c_κ ≤ -κ.im ∧ -κ.im ≤ P.C_κ ∧ ‖κ‖ ≤ P.C_κ)
    (hWdiag : ∀ i : {x // x ∈ st_sweep.activeSet},
      let P_r := stageResetParams st_sweep (ht_sw ▸ H.clock_pos (s + 1)) (fun i hi => lt_of_lt_of_le P.hcell_pos (hell_sw i hi).1) hTT_sw
      let r_sw : {x // x ∈ st_sweep.activeSet} → ℂ := fun k => (st_sweep.site k.1).rExact
      ‖(P_r.siteWdiag (r_sw + z₁) i) ^ 2 - (P_r.siteWdiag r_sw i) ^ 2‖ ≤ M_diag)
    (hB_pre : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + st_sweep.activeK)) ρ_pre)
    (hB_margin : let L_A := 2 * P.M_aux + 2 * st_sweep.t * C_r_pre + st_sweep.t * θ₁; let C_G := Real.sqrt (M_G / c_r_pre)
      ρ_pre + (st_sweep.t * M_diag + (4 * (M_A + M_A') * L_A * C_G ^ 2 + 6 * M_A ^ 2 * C_G ^ 2 / c_r_pre) * θ₁) / 2 ≤ P.ρ_shift)
    (hH_in : ∀ i : {x // x ∈ st_sweep.activeSet}, st_sweep.activeRowFourthSum i ≤ H_pre)
    (hH_margin : let L_A := 2 * P.M_aux + 2 * st_sweep.t * C_r_pre + st_sweep.t * θ₁; let C_row := max (1 / A_min) M_G; let C_G := Real.sqrt (M_G / c_r_pre)
      let C_4 := M_A' * Real.sqrt (4 * C_G * C_row ^ 2 / c_r_pre)
      ((1 + (L_A / A_min) * θ₁) * H_pre ^ (1 / 4 : ℝ) + C_4 * st_sweep.t ^ (1 / 4 : ℝ) * ψ₁) ^ 4 ≤ (3 / 4 : ℝ) * st_sweep.t ^ (1 + Freedman.deltaPar))
    (hsp_pre : ∀ i ∈ st_sweep.activeSet, ∀ j ∈ st_sweep.activeSet, i ≠ j → st_sweep.activeOffDiagWnorm i j ≤ C_sp_pre * (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar))
    (hsp_near : let L_A := 2 * P.M_aux + 2 * st_sweep.t * C_r_pre + st_sweep.t * θ₁; let C_row := max (1 / A_min) M_G; let C_G := Real.sqrt (M_G / c_r_pre)
      (1 + (L_A / A_min) * θ₁) * C_sp_pre + 4 * M_A' * C_G * C_row * st_sweep.t ^ (-3 * Freedman.betaPar) * ψ₁ ≤ P.C_sp)
    (hmet_far : P.C_met * st_sweep.t ^ (-(103 / 100 : ℝ)) ≤ (1 / 4 : ℝ) * st_sweep.t ^ (-3 : ℝ))
    (hsp_far : M_A' * (4 / (st_sweep.t * (c_r_pre / 2))) * (384 / (c_r_pre * st_sweep.t)) * (6 / ((c_r_pre / 384) * st_sweep.t ^ (-2 : ℝ)) ^ 3) ≤ P.C_sp)
    (hbroad_pre : ∀ u : {x // x ∈ st_sweep.activeSet} → ℂ, (∑ i, u i = 0) →
      c_broad_pre * (Traces.vecNormSq u + st_sweep.t0 * st_sweep.t * TrialUpdates.torusInvLap H.L (st_sweep.zeroPadActive u)) ≤ st_sweep.activeInvForm u ∧
      st_sweep.activeInvForm u ≤ C_broad_pre * (Traces.vecNormSq u + st_sweep.t0 * st_sweep.t * TrialUpdates.torusInvLap H.L (st_sweep.zeroPadActive u)))
    (hsharp_pre : ∀ u : {x // x ∈ st_sweep.activeSet} → ℂ, (∑ i, u i = 0) →
      st_sweep.activeInvForm u ≤ D_sharp_pre * (∑ i : {x // x ∈ st_sweep.activeSet}, (st_sweep.siteP i.1)⁻¹ ^ 2 * ‖u i‖ ^ 2) + C_sharp_pre * st_sweep.t * TrialUpdates.torusInvLap H.L (st_sweep.zeroPadActive u))
    (hDsharp_nn : 0 ≤ D_sharp_pre)
    (hform_margin : let L_A := 2 * P.M_aux + 2 * st_sweep.t * C_r_pre + st_sweep.t * θ₁
      let ε_form := (5 + 12 * (C_r_pre / c_r_pre) ^ 2) * (θ₁ / c_r_pre); let ε_p := 2 * θ₁ / c_r_pre + 2 * L_A * θ₁ / A_min
      ε_form < 1 ∧ ε_p < 1 ∧ P.c_broad ≤ (1 + ε_form)⁻¹ * c_broad_pre ∧ (1 - ε_form)⁻¹ * C_broad_pre ≤ P.C_broad ∧
      (1 - ε_form)⁻¹ * (1 + ε_p) ^ 2 * D_sharp_pre ≤ D_pre1 ∧ D_pre1 ≤ 1 + st_sweep.t ^ Freedman.kPar ∧
      (1 - ε_form)⁻¹ * C_sharp_pre ≤ C_s_pre1 ∧ C_s_pre1 ≤ P.C_sharp) :
    let t' := H.clock (s + 1); let r_sw : {i // i ∈ st_sweep.activeSet} → ℂ := fun i => (st_sweep.site i.1).rExact
    let st_pre1 := updateActiveR st_sweep (r_sw + z₁) rStored₁
    (S_col P.Nc ≤ st_in.t ^ (Freedman.deltaPar / 2 + Freedman.etaPar / 8) ∧ P.q * S_col P.Nc ≤ t' ^ (Freedman.deltaPar / 2 + Freedman.etaPar / 8) ∧
      U_end ≤ ((2 * M_ov + 1) * P.q ^ (-Freedman.sPar)) * t' ^ Freedman.sPar ∧
      P.q ^ 2 * H_end / t' ^ (1 + Freedman.deltaPar) ≤ P.q ^ (1 - Freedman.deltaPar) * ((3 / 4 : ℝ) + (2 * M_ov + 1) * st_in.t ^ (Freedman.kPar / 4)) ∧
      P.q ^ (1 - Freedman.deltaPar) < 1 ∧ W_end ≤ P.C_sp + (2 * M_ov + 1) * st_in.t ^ Freedman.sPar) ∧
    st_pre1.stage = s + 1 ∧ LegalStageBoundary P H η st_pre1 := by
  intro t' r_sw st_pre1
  have ht_in_eq : st_in.t = H.clock s := by rw [hleg_in.t_eq, hs_in]
  have hsum := full_Nc_color_sweep_summation P H nearTiles tileRec (ht_in_eq ▸ H.clock_pos s) (ht_in_eq ▸ H.clock_le_one s)
    hcard S_col hS0 hS_step hU_tot hH_tot hW_tot hU_conv_tail hH_conv_tail
  rw [show P.q * st_in.t = t' by rw [ht_in_eq, ← H.clock_succ s]] at hsum
  have hleg_post : LegalStageBoundary P H η st_pre1 :=
    postReset_legalStageBoundary P H η st_sweep (by omega) (by rw [hstage_sw]; exact ht_sw) ht0_sw hE_sw hterm_sw hcoupled_sw hend_sw hell_sw ha_sw
      hmetric_sw hfrac_sw hTT_sw z₁ rStored₁ hcr_pos hcr_le hcr12 hAmin hMA hMA' hMG hMdiag hHpre hCsp_pre hcb_pre hθ0 hθ4 hψ0 hz₁ hBP₁
      (by convert hU_zero₁ using 2) hstored₁ hr_pre hA_pre hGdiag hr_margin hA_margin hκ_post (fun i => by convert hWdiag i using 2)
      hB_pre hB_margin hH_in hH_margin hsp_pre hsp_near hmet_far hsp_far hbroad_pre hsharp_pre hDsharp_nn
      ⟨hform_margin.1, hform_margin.2.1, hform_margin.2.2.1, hform_margin.2.2.2.1,
        hform_margin.2.2.2.2.1.trans hform_margin.2.2.2.2.2.1, hform_margin.2.2.2.2.2.2.1.trans hform_margin.2.2.2.2.2.2.2⟩
  exact ⟨hsum, hstage_sw, hleg_post⟩

/-- **Non-Clearing Stage Transition (`s → s + 1`)**:
For any stage where clearing is omitted (in particular `s + 1 > H.J_clear`), builds a complete
`StageState.StageTransitionOutput P H η s` directly from the preliminary sweep + first reset,
together with `Replay.cellCount stageCuts ≤ cellBound`. -/
def nonClearing_stage_transition (P : ScaleParams) (H : HorizonConfig P)
    (η : Torus3D H.L → Bool) (s : ℕ)
    (st_sweep : ℝ → GlobalStageState H.L)
    (z₁ rStored₁ : (E : ℝ) → {i // i ∈ (st_sweep E).activeSet} → ℂ)
    (stageCuts : Finset ℝ) (cellBound : ℕ)
    (hlegal : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (stageCuts : Set ℝ) →
      let st_pre1 := updateActiveR (st_sweep E) (fun i => ((st_sweep E).site i.1).rExact + z₁ E i) (rStored₁ E)
      st_pre1.stage = s + 1 ∧ LegalStageBoundary P H η st_pre1)
    (hactive_const : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v,
      Replay.sameCell stageCuts E₁ E₂ → (st_sweep E₁).activeSet = (st_sweep E₂).activeSet) :
    StageTransitionOutput P H η s where
  nextState := fun E =>
    updateActiveR (st_sweep E) (fun i => ((st_sweep E).site i.1).rExact + z₁ E i) (rStored₁ E)
  stageCuts := stageCuts
  cellBound := cellBound
  legal_next := hlegal
  active_const_on_cells := fun E₁ h1 E₂ h2 hsame => hactive_const E₁ h1 E₂ h2 hsame

end PrelimSweepAndFirstReset

/-!
================================================================================
## Section 2: Snapshot Pending Components, Translation-Equivariant Anchor,
Zero-Class Cut Box Geometry & `HeatBoxInput` Construction

================================================================================
-/

section SnapshotComponentsAndCutBoxes

open Classical

/-! ### 2A. `R`-Connected Pending Components on `Torus3D L` -/

/-- Symmetric distance-`≤ R` adjacency edge on a subset `S ⊆ Torus3D L`. -/
def pendEdge {L : ℕ} [NeZero L] (S : Finset (Torus3D L)) (R : ℕ) (x y : Torus3D L) : Prop :=
  x ∈ S ∧ y ∈ S ∧ ResetGeom.torusL1Dist L x y ≤ R

/-- `R`-connectivity relation on `S ⊆ Torus3D L` (reflexive-transitive closure of `pendEdge`). -/
def pendConn {L : ℕ} [NeZero L] (S : Finset (Torus3D L)) (R : ℕ) (x y : Torus3D L) : Prop :=
  Relation.ReflTransGen (pendEdge S R) x y

lemma pendEdge_symm {L : ℕ} [NeZero L] {S : Finset (Torus3D L)} {R : ℕ} {x y : Torus3D L}
    (h : pendEdge S R x y) : pendEdge S R y x :=
  ⟨h.2.1, h.1, by rw [ResetGeom.torusL1Dist_comm]; exact h.2.2⟩

lemma pendConn_refl {L : ℕ} [NeZero L] (S : Finset (Torus3D L)) (R : ℕ) (x : Torus3D L) :
    pendConn S R x x := Relation.ReflTransGen.refl

lemma pendConn_trans {L : ℕ} [NeZero L] {S : Finset (Torus3D L)} {R : ℕ} {x y z : Torus3D L}
    (hxy : pendConn S R x y) (hyz : pendConn S R y z) : pendConn S R x z :=
  Relation.ReflTransGen.trans hxy hyz

lemma pendConn_symm {L : ℕ} [NeZero L] {S : Finset (Torus3D L)} {R : ℕ} {x y : Torus3D L}
    (h : pendConn S R x y) : pendConn S R y x := by
  induction h with
  | refl => exact pendConn_refl S R x
  | tail _ he ih => exact pendConn_trans (Relation.ReflTransGen.single (pendEdge_symm he)) ih

/-- The `R`-connected component of `x` in `S ⊆ Torus3D L`. -/
def pendComp {L : ℕ} [NeZero L] (S : Finset (Torus3D L)) (R : ℕ) (x : Torus3D L) : Finset (Torus3D L) :=
  S.filter (fun y => pendConn S R x y)

/-- Complete partition of `S` into its `R`-connected components. -/
def pendComponents {L : ℕ} [NeZero L] (S : Finset (Torus3D L)) (R : ℕ) : Finset (Finset (Torus3D L)) :=
  S.image (pendComp S R)

lemma mem_pendComp_self {L : ℕ} [NeZero L] {S : Finset (Torus3D L)} {R : ℕ} {x : Torus3D L}
    (hx : x ∈ S) : x ∈ pendComp S R x :=
  Finset.mem_filter.mpr ⟨hx, pendConn_refl S R x⟩

lemma pendComp_subset {L : ℕ} [NeZero L] (S : Finset (Torus3D L)) (R : ℕ) (x : Torus3D L) :
    pendComp S R x ⊆ S := Finset.filter_subset _ S

lemma pendComp_eq_of_mem {L : ℕ} [NeZero L] {S : Finset (Torus3D L)} {R : ℕ} {x y : Torus3D L}
    (hy : y ∈ pendComp S R x) : pendComp S R y = pendComp S R x := by
  have hxy : pendConn S R x y := (Finset.mem_filter.mp hy).2
  ext z; simp only [pendComp, Finset.mem_filter]
  exact ⟨fun ⟨hz, hyz⟩ => ⟨hz, pendConn_trans hxy hyz⟩,
    fun ⟨hz, hxz⟩ => ⟨hz, pendConn_trans (pendConn_symm hxy) hxz⟩⟩

lemma pendComponents_nonempty {L : ℕ} [NeZero L] {S : Finset (Torus3D L)} {R : ℕ}
    {B : Finset (Torus3D L)} (hB : B ∈ pendComponents S R) : B.Nonempty := by
  rcases Finset.mem_image.mp hB with ⟨x, hx, rfl⟩
  exact ⟨x, mem_pendComp_self hx⟩

lemma pendComponents_subset {L : ℕ} [NeZero L] {S : Finset (Torus3D L)} {R : ℕ}
    {B : Finset (Torus3D L)} (hB : B ∈ pendComponents S R) : B ⊆ S := by
  rcases Finset.mem_image.mp hB with ⟨x, _, rfl⟩
  exact pendComp_subset S R x

/-- **Exact Partition Property**: the union of all `R`-connected components equals `S`. -/
theorem pendComponents_biUnion_eq {L : ℕ} [NeZero L] (S : Finset (Torus3D L)) (R : ℕ) :
    (pendComponents S R).biUnion id = S := by
  ext x; simp only [Finset.mem_biUnion, id_eq, pendComponents, Finset.mem_image]
  constructor
  · rintro ⟨B, ⟨y, _, rfl⟩, hx⟩; exact pendComp_subset S R y hx
  · intro hx; exact ⟨pendComp S R x, ⟨x, hx, rfl⟩, mem_pendComp_self hx⟩

/-- **Strict `> R` Separation & Disjointness of Distinct Snapshot Components**. -/
theorem pendComponents_pairwise_separated {L : ℕ} [NeZero L] (S : Finset (Torus3D L)) (R : ℕ)
    {B₁ B₂ : Finset (Torus3D L)} (h1 : B₁ ∈ pendComponents S R) (h2 : B₂ ∈ pendComponents S R)
    (hne : B₁ ≠ B₂) :
    (∀ u ∈ B₁, ∀ v ∈ B₂, R < ResetGeom.torusL1Dist L u v) ∧ Disjoint B₁ B₂ := by
  have hsep : ∀ u ∈ B₁, ∀ v ∈ B₂, R < ResetGeom.torusL1Dist L u v := by
    intro u hu v hv
    by_contra hle; push Not at hle
    rcases Finset.mem_image.mp h1 with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨x₂, _, rfl⟩
    have huS : u ∈ S := (Finset.mem_filter.mp hu).1
    have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
    have hcomp_u := pendComp_eq_of_mem hu
    have hcomp_v := pendComp_eq_of_mem hv
    have hv_in_u : v ∈ pendComp S R u :=
      Finset.mem_filter.mpr ⟨hvS, Relation.ReflTransGen.single ⟨huS, hvS, hle⟩⟩
    exact hne (hcomp_u.symm.trans ((pendComp_eq_of_mem hv_in_u).symm.trans hcomp_v))
  refine ⟨hsep, Finset.disjoint_left.mpr fun u hu1 hu2 => ?_⟩
  have hgt := hsep u hu1 u hu2
  rw [ResetGeom.torusL1Dist_self] at hgt
  omega

/-- Valid `pendEdge`-walk predicate for bounding component diameter via cycle erasure. -/
private def IsPendWalk {L : ℕ} [NeZero L] (S : Finset (Torus3D L)) (R : ℕ) : List (Torus3D L) → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => pendEdge S R u v ∧ IsPendWalk S R (v :: rest)

private lemma exists_pendWalk_of_pendConn {L : ℕ} [NeZero L] {S : Finset (Torus3D L)} {R : ℕ} {x y : Torus3D L} (h : pendConn S R x y) :
    ∃ p : List (Torus3D L), p ≠ [] ∧ p.head? = some x ∧ p.getLast? = some y ∧ IsPendWalk S R p := by
  induction h with
  | refl => exact ⟨[x], by simp, rfl, rfl, trivial⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨p, hpne, hhead, hlast, hwalk⟩
    refine ⟨p ++ [c], by simp, by cases p with | nil => exact absurd rfl hpne | cons a t => simpa using hhead, by simp, ?_⟩
    clear hhead
    induction p with
    | nil => exact absurd rfl hpne
    | cons a t iht =>
      cases t with
      | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast; exact ⟨hbc, trivial⟩
      | cons d rest => simp only [List.cons_append]; exact ⟨hwalk.1, iht (by simp) (by simpa using hlast) hwalk.2⟩

private lemma exists_nodup_pendWalk {L : ℕ} [NeZero L] {S : Finset (Torus3D L)} {R : ℕ} :
    ∀ (n : ℕ) (p : List (Torus3D L)) (x y : Torus3D L), p.length ≤ n → p ≠ [] → p.head? = some x → p.getLast? = some y → IsPendWalk S R p →
      ∃ q : List (Torus3D L), q.Nodup ∧ q ≠ [] ∧ q.head? = some x ∧ q.getLast? = some y ∧ IsPendWalk S R q ∧ (∀ u ∈ q, u ∈ p) := by
  intro n; induction n with
  | zero => intro p _ _ hlen hpne; cases p <;> simp at hlen hpne
  | succ n ih =>
    intro p x y hlen hpne hhead hlast hwalk
    cases p with
    | nil => exact absurd rfl hpne
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      cases t with
      | nil => exact ⟨[a], by simp, by simp, rfl, hlast, trivial, fun _ hu => hu⟩
      | cons b rest =>
        by_cases ha : a ∈ b :: rest
        · have hex : ∀ (l : List (Torus3D L)), a ∈ l → l.getLast? = some y → IsPendWalk S R l →
              ∃ suf : List (Torus3D L), suf.length ≤ l.length ∧ suf ≠ [] ∧ suf.head? = some a ∧ suf.getLast? = some y ∧ IsPendWalk S R suf ∧ (∀ u ∈ suf, u ∈ l) := by
            intro l; induction l with
            | nil => intro hmem; simp at hmem
            | cons c cs ihl =>
              intro hmem hls hwl; rcases List.mem_cons.mp hmem with rfl | hcs
              · exact ⟨a :: cs, le_rfl, by simp, rfl, hls, hwl, fun _ hu => hu⟩
              · cases cs with
                | nil => simp at hcs
                | cons d ds =>
                  rcases ihl hcs (by simpa using hls) hwl.2 with ⟨suf, hlen', hne', hh', hl', hw', hsub'⟩
                  exact ⟨suf, by simp at hlen' ⊢; omega, hne', hh', hl', hw', fun u hu => List.mem_cons_of_mem c (hsub' u hu)⟩
          rcases hex (b :: rest) ha (by simpa using hlast) hwalk.2 with ⟨suf, hsuf_len, hsuf_ne, hsuf_head, hsuf_last, hsuf_walk, hsuf_sub⟩
          have hlt : suf.length ≤ n := by simp only [List.length_cons] at hlen hsuf_len; omega
          rcases ih suf a y hlt hsuf_ne hsuf_head hsuf_last hsuf_walk with ⟨q, hqnd, hqne, hqh, hql, hqw, hqsub⟩
          exact ⟨q, hqnd, hqne, hqh, hql, hqw, fun u hu => List.mem_cons_of_mem a (hsuf_sub u (hqsub u hu))⟩
        · have hlen_t : (b :: rest).length ≤ n := by simp only [List.length_cons] at hlen ⊢; omega
          rcases ih (b :: rest) b y hlen_t (by simp) rfl (by simpa using hlast) hwalk.2 with ⟨q, hqnd, hqne, hqh, hql, hqw, hqsub⟩
          cases q with
          | nil => exact absurd rfl hqne
          | cons q0 qs =>
            simp only [List.head?_cons, Option.some.injEq] at hqh; rcases hqh with rfl
            refine ⟨a :: q0 :: qs, List.nodup_cons.mpr ⟨fun hmem => ha (hqsub a hmem), hqnd⟩, by simp, rfl, by simpa using hql, ⟨hwalk.1, hqw⟩, fun u hu => ?_⟩
            rcases List.mem_cons.mp hu with rfl | hu'; exact List.mem_cons_self; exact List.mem_cons_of_mem a (hqsub u hu')

private lemma pendWalk_mem_comp {L : ℕ} [NeZero L] {S : Finset (Torus3D L)} {R : ℕ} :
    ∀ {p : List (Torus3D L)} {x : Torus3D L}, p.head? = some x → IsPendWalk S R p → ∀ u ∈ p, pendConn S R x u := by
  intro p; induction p with
  | nil => intro _ hh; simp at hh
  | cons a t ih =>
    intro x hh hw u hu; simp only [List.head?_cons, Option.some.injEq] at hh; rcases hh with rfl
    rcases List.mem_cons.mp hu with rfl | hut
    · exact pendConn_refl S R u
    · cases t with | nil => simp at hut | cons b rest => exact pendConn_trans (Relation.ReflTransGen.single hw.1) (ih rfl hw.2 u hut)

private lemma torusL1Dist_le_of_pendWalk {L : ℕ} [NeZero L] {S : Finset (Torus3D L)} {R : ℕ} :
    ∀ {p : List (Torus3D L)} {x y : Torus3D L}, p.head? = some x → p.getLast? = some y → IsPendWalk S R p →
      ResetGeom.torusL1Dist L x y ≤ (p.length - 1) * R := by
  intro p; induction p with
  | nil => intro _ _ hh; simp at hh
  | cons a t ih =>
    intro x y hh hl hw; simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    cases t with
    | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl; simp [ResetGeom.torusL1Dist_self]
    | cons b rest =>
      have hrest := ih rfl (by simpa using hl) hw.2; have htri := ResetGeom.torusL1Dist_triangle L a b y; have hstep := hw.1.2.2
      have hlen : ((a :: b :: rest).length - 1) * R = R + ((b :: rest).length - 1) * R := by
        simp only [List.length_cons]; rw [show rest.length + 1 + 1 - 1 = 1 + (rest.length + 1 - 1) by omega, Nat.add_mul, one_mul]
      omega

/-- **Snapshot Component Diameter Bound**:
Every `R`-connected component `B ∈ pendComponents S R` has `ℓ¹`-diameter at most `(B.card - 1) * R`. -/
theorem pendComp_diam_le {L : ℕ} [NeZero L] {S : Finset (Torus3D L)} {R : ℕ} {B : Finset (Torus3D L)} (hB : B ∈ pendComponents S R) :
    ∀ x ∈ B, ∀ y ∈ B, ResetGeom.torusL1Dist L x y ≤ (B.card - 1) * R := by
  rcases Finset.mem_image.mp hB with ⟨x₀, _, rfl⟩; intro x hx y hy
  have hxy := pendConn_trans (pendConn_symm (Finset.mem_filter.mp hx).2) (Finset.mem_filter.mp hy).2
  rcases exists_pendWalk_of_pendConn hxy with ⟨p, hpne, hhead, hlast, hwalk⟩
  rcases exists_nodup_pendWalk p.length p x y le_rfl hpne hhead hlast hwalk with ⟨q, hqnd, _, hqh, hql, hqw, _⟩
  have hq_sub : q.toFinset ⊆ pendComp S R x₀ := fun u hu => by
    have hconn_xu := pendWalk_mem_comp hqh hqw u (List.mem_toFinset.mp hu)
    have huS : u ∈ S := by cases hconn_xu with | refl => exact (Finset.mem_filter.mp hx).1 | tail _ hedge => exact hedge.2.1
    exact Finset.mem_filter.mpr ⟨huS, pendConn_trans (Finset.mem_filter.mp hx).2 hconn_xu⟩
  have hq_len : q.length ≤ (pendComp S R x₀).card := (List.toFinset_card_of_nodup hqnd).symm.trans_le (Finset.card_le_card hq_sub)
  exact (torusL1Dist_le_of_pendWalk hqh hql hqw).trans (Nat.mul_le_mul_right R (Nat.sub_le_sub_right hq_len 1))

/-- **Translation Equivariance of Torus `ℓ¹` Distance**: `d_1(x + h, y + h) = d_1(x, y)`. -/
lemma torusL1Dist_translate {L : ℕ} [NeZero L] (x y h : Torus3D L) :
    ResetGeom.torusL1Dist L (x + h) (y + h) = ResetGeom.torusL1Dist L x y :=
  Finset.sum_congr rfl fun _ _ => by simp only [ResetGeom.zmodDist, Pi.add_apply, add_sub_add_right_eq_sub]

/-- **Translation Equivariance of `R`-Connected Components**. -/
theorem pendComp_translate {L : ℕ} [NeZero L] (S : Finset (Torus3D L)) (R : ℕ) (x h : Torus3D L) :
    pendComp (S.image (· + h)) R (x + h) = (pendComp S R x).image (· + h) := by
  have hmem_shift : ∀ w : Torus3D L, w + h ∈ S.image (· + h) ↔ w ∈ S := fun w =>
    ⟨fun hw => by rcases Finset.mem_image.mp hw with ⟨z, hz, heq⟩; rwa [add_right_cancel heq] at hz, fun hw => Finset.mem_image_of_mem _ hw⟩
  have hedge_iff : ∀ u v : Torus3D L, pendEdge (S.image (· + h)) R (u + h) (v + h) ↔ pendEdge S R u v := fun u v => by
    unfold pendEdge; simp only [hmem_shift, torusL1Dist_translate]
  have hconn_fwd : ∀ u v : Torus3D L, pendConn S R u v → pendConn (S.image (· + h)) R (u + h) (v + h) := by
    intro u v hc; induction hc with
    | refl => exact pendConn_refl _ _ _ | tail _ he ih => exact pendConn_trans ih (Relation.ReflTransGen.single ((hedge_iff _ _).mpr he))
  have hconn_bwd : ∀ u v : Torus3D L, pendConn (S.image (· + h)) R u v → pendConn S R (u - h) (v - h) := by
    intro u v hc; induction hc with
    | refl => exact pendConn_refl _ _ _
    | @tail b c _ he ih => exact pendConn_trans ih (Relation.ReflTransGen.single ((hedge_iff (b - h) (c - h)).mp (by simpa [sub_add_cancel] using he)))
  ext w; simp only [pendComp, Finset.mem_filter, Finset.mem_image]; constructor
  · rintro ⟨⟨y, hyS, rfl⟩, hc⟩; exact ⟨y, ⟨hyS, by simpa [add_sub_cancel_right] using hconn_bwd (x + h) (y + h) hc⟩, rfl⟩
  · rintro ⟨y, ⟨hyS, hc⟩, rfl⟩; exact ⟨⟨y, hyS, rfl⟩, hconn_fwd x y hc⟩

/-- Eligible small snapshot pending components (`|B| ≤ t^{-ν}`). -/
def eligibleSmallComponents {L : ℕ} [NeZero L] (st : GlobalStageState L) (R_conn : ℕ) : Finset (Finset (Torus3D L)) :=
  (pendComponents st.pendingSet R_conn).filter (fun B => (B.card : ℝ) ≤ st.t ^ (-Freedman.nuPar))

/-! ### 2B. Translation-Equivariant Deterministic Anchor Selection -/

private lemma balRep1D_cast {L : ℕ} [NeZero L] (a : ZMod L) : ((Operator.balRep1D L a : ℤ) : ZMod L) = a := by
  unfold Operator.balRep1D; split_ifs <;> simp

private lemma balRep1D_natAbs_eq_zmodDist {L : ℕ} [NeZero L] (a b : ZMod L) :
    (Operator.balRep1D L (b - a)).natAbs = ResetGeom.zmodDist a b := by
  rw [ResetGeom.zmodDist_comm, StageState.zmodDist_eq_zmodAbs_sub]; unfold Operator.balRep1D TrialUpdates.zmodAbs
  have hlt : (b - a).val < L := ZMod.val_lt _
  split_ifs with h
  · rw [min_eq_left (by omega), Int.natAbs_natCast]
  · rw [min_eq_right (by omega), show ((b - a).val : ℤ) - (L : ℤ) = -((L - (b - a).val : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast]

private lemma balRep1D_zero {L : ℕ} [NeZero L] : Operator.balRep1D L 0 = 0 := by unfold Operator.balRep1D; simp

/-- Relative locally unwrapped integer displacement `(δ₀, δ₁, δ₂) ∈ ℤ³` from `u` to `v` on `Torus3D L`. -/
def relCoord (L : ℕ) (u v : Torus3D L) : ℤ × ℤ × ℤ :=
  (Operator.balRep1D L (v 0 - u 0), Operator.balRep1D L (v 1 - u 1), Operator.balRep1D L (v 2 - u 2))

lemma relCoord_self {L : ℕ} [NeZero L] (u : Torus3D L) : relCoord L u u = (0, 0, 0) := by simp [relCoord, balRep1D_zero]

/-- Exact translation invariance of `relCoord`: `relCoord L (u + h) (v + h) = relCoord L u v`. -/
lemma relCoord_translate (L : ℕ) (u v h : Torus3D L) : relCoord L (u + h) (v + h) = relCoord L u v := by simp [relCoord, Pi.add_apply]

/-- Exact 1D cocycle identity for `balRep1D` whenever pairwise distances are `< L / 3`. -/
private lemma balRep1D_cocycle {L : ℕ} [NeZero L] (a b c : ZMod L)
    (hsmall : ResetGeom.zmodDist a b + ResetGeom.zmodDist b c + ResetGeom.zmodDist a c < L) :
    Operator.balRep1D L (b - a) + Operator.balRep1D L (c - b) = Operator.balRep1D L (c - a) := by
  let x := Operator.balRep1D L (b - a); let y := Operator.balRep1D L (c - b); let z := Operator.balRep1D L (c - a)
  set k : ℤ := x + y - z
  have hk_cast : (k : ZMod L) = 0 := by dsimp only [k, x, y, z]; push_cast; rw [balRep1D_cast, balRep1D_cast, balRep1D_cast]; ring
  have hdvd : (L : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k L).mp hk_cast
  have habs : k.natAbs < L := by
    have h1 := balRep1D_natAbs_eq_zmodDist a b; have h2 := balRep1D_natAbs_eq_zmodDist b c; have h3 := balRep1D_natAbs_eq_zmodDist a c
    have hk_le : k.natAbs ≤ x.natAbs + y.natAbs + z.natAbs := by
      dsimp only [k]; rw [sub_eq_add_neg]; exact (Int.natAbs_add_le _ _).trans (by rw [Int.natAbs_neg]; exact Nat.add_le_add_right (Int.natAbs_add_le x y) _)
    omega
  have hk0 : k = 0 := by
    rcases hdvd with ⟨m, hm⟩
    have hm0 : m = 0 := by
      by_contra hne; have hm1 : 1 ≤ m.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne)
      have hmul : L ≤ k.natAbs := by rw [hm, Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.le_mul_of_pos_right L hm1
      omega
    rw [hm, hm0, mul_zero]
  dsimp only [k, x, y, z] at hk0; omega

/-- Strict 3-coordinate lexicographic positivity on `ℤ × ℤ × ℤ`. -/
def lex3Pos (v : ℤ × ℤ × ℤ) : Prop := 0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2.1) ∨ (v.1 = 0 ∧ v.2.1 = 0 ∧ 0 < v.2.2)

/-- Locally unwrapped lexicographic order `u < v` on `Torus3D L`: `relCoord L u v > (0, 0, 0)` in `Lex(ℤ³)`. -/
def unwrappedLt (L : ℕ) (u v : Torus3D L) : Prop := lex3Pos (relCoord L u v)

lemma unwrappedLt_translate (L : ℕ) (u v h : Torus3D L) : unwrappedLt L (u + h) (v + h) ↔ unwrappedLt L u v := by simp [unwrappedLt, relCoord_translate]
lemma unwrappedLt_irrefl {L : ℕ} [NeZero L] (u : Torus3D L) : ¬ unwrappedLt L u u := by simp [unwrappedLt, lex3Pos, relCoord_self]

private lemma lex3Pos_add {a b c d e f : ℤ} (h1 : lex3Pos (a, b, c)) (h2 : lex3Pos (d, e, f)) : lex3Pos (a + d, b + e, c + f) := by
  unfold lex3Pos at h1 h2 ⊢; dsimp only at h1 h2 ⊢
  rcases h1 with ha | ⟨ha, hb⟩ | ⟨ha, hb, hc⟩ <;> rcases h2 with hd | ⟨hd, he⟩ | ⟨hd, he, hf⟩ <;>
    first | (left; omega) | (right; left; exact ⟨by omega, by omega⟩) | (right; right; exact ⟨by omega, by omega, by omega⟩)

private lemma zmodDist_le_torusL1Dist {L : ℕ} [NeZero L] (a b : Torus3D L) (d : Fin 3) : ResetGeom.zmodDist (a d) (b d) ≤ ResetGeom.torusL1Dist L a b :=
  Finset.single_le_sum (f := fun i : Fin 3 => ResetGeom.zmodDist (a i) (b i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)

lemma unwrappedLt_trans_of_small {L : ℕ} [NeZero L] {u v w : Torus3D L}
    (hsmall : ResetGeom.torusL1Dist L u v + ResetGeom.torusL1Dist L v w + ResetGeom.torusL1Dist L u w < L)
    (huv : unwrappedLt L u v) (hvw : unwrappedLt L v w) : unwrappedLt L u w := by
  have hc : ∀ d : Fin 3, Operator.balRep1D L (v d - u d) + Operator.balRep1D L (w d - v d) = Operator.balRep1D L (w d - u d) := fun d =>
    balRep1D_cocycle (u d) (v d) (w d) (by have := zmodDist_le_torusL1Dist u v d; have := zmodDist_le_torusL1Dist v w d; have := zmodDist_le_torusL1Dist u w d; omega)
  unfold unwrappedLt relCoord at huv hvw ⊢; rw [← hc 0, ← hc 1, ← hc 2]; exact lex3Pos_add huv hvw

lemma unwrappedLt_trichotomous_of_small {L : ℕ} [NeZero L] {u v : Torus3D L}
    (hsmall : 2 * ResetGeom.torusL1Dist L u v < L) (hne : u ≠ v) : unwrappedLt L u v ∨ unwrappedLt L v u := by
  have hneg : ∀ d : Fin 3, Operator.balRep1D L (u d - v d) = -Operator.balRep1D L (v d - u d) := fun d => by
    have hle := zmodDist_le_torusL1Dist u v d
    have hc := balRep1D_cocycle (u d) (v d) (u d) (by rw [ResetGeom.zmodDist_comm (v d) (u d), ResetGeom.zmodDist_self]; omega)
    rw [sub_self, balRep1D_zero] at hc; linarith
  have hnz : relCoord L u v ≠ (0, 0, 0) := fun h0 => hne <| funext fun d => by
    have hcd : Operator.balRep1D L (v d - u d) = 0 := by fin_cases d; exact congrArg Prod.fst h0; exact congrArg (fun p => p.2.1) h0; exact congrArg (fun p => p.2.2) h0
    exact (sub_eq_zero.mp (by rw [← balRep1D_cast (v d - u d), hcd, Int.cast_zero])).symm
  unfold unwrappedLt lex3Pos relCoord; rw [hneg 0, hneg 1, hneg 2]; dsimp only
  have hne_or : Operator.balRep1D L (v 0 - u 0) ≠ 0 ∨ Operator.balRep1D L (v 1 - u 1) ≠ 0 ∨ Operator.balRep1D L (v 2 - u 2) ≠ 0 := by
    by_contra hall; push Not at hall; exact hnz (Prod.ext hall.1 (Prod.ext hall.2.1 hall.2.2))
  rcases lt_trichotomy (0 : ℤ) (Operator.balRep1D L (v 0 - u 0)) with h0 | h0 | h0
  · exact Or.inl (Or.inl h0)
  · rcases lt_trichotomy (0 : ℤ) (Operator.balRep1D L (v 1 - u 1)) with h1 | h1 | h1
    · exact Or.inl (Or.inr (Or.inl ⟨h0.symm, h1⟩))
    · rcases lt_trichotomy (0 : ℤ) (Operator.balRep1D L (v 2 - u 2)) with h2 | h2 | h2
      · exact Or.inl (Or.inr (Or.inr ⟨h0.symm, h1.symm, h2⟩))
      · exfalso; rcases hne_or with c | c | c <;> omega
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inl (by omega))

/-- **Unique Locally Unwrapped Lexicographic Minimum**:
Every nonempty small component `B` with `3 * diam₁(B) < L` has a UNIQUE minimum under `unwrappedLt`. -/
theorem exists_unique_unwrappedMin {L : ℕ} [NeZero L] (B : Finset (Torus3D L))
    (hB : B.Nonempty) (hdiam : ∀ u ∈ B, ∀ v ∈ B, 3 * ResetGeom.torusL1Dist L u v < L) :
    ∃! a : Torus3D L, a ∈ B ∧ ∀ b ∈ B, b ≠ a → unwrappedLt L a b := by
  have hex : ∀ S : Finset (Torus3D L), S ⊆ B → S.Nonempty → ∃ a ∈ S, ∀ b ∈ S, b ≠ a → unwrappedLt L a b := by
    intro S; induction S using Finset.induction with
    | empty => intro _ hne; exact absurd hne Finset.not_nonempty_empty
    | @insert x s hx ih =>
      intro hsub _; by_cases hs : s.Nonempty
      · rcases ih ((Finset.subset_insert x s).trans hsub) hs with ⟨m, hm, hmin⟩
        have hxB := hsub (Finset.mem_insert_self x s); have hmB := hsub (Finset.mem_insert_of_mem hm)
        have hxm : x ≠ m := fun h => hx (h ▸ hm)
        rcases unwrappedLt_trichotomous_of_small (by have := hdiam x hxB m hmB; omega) hxm with hlt | hlt
        · refine ⟨x, Finset.mem_insert_self x s, fun b hb hbx => ?_⟩
          rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact absurd rfl hbx
          · by_cases hbm : b = m
            · exact hbm ▸ hlt
            · have hbB := hsub (Finset.mem_insert_of_mem hbs)
              exact unwrappedLt_trans_of_small (by have := hdiam x hxB m hmB; have := hdiam m hmB b hbB; have := hdiam x hxB b hbB; omega) hlt (hmin b hbs hbm)
        · exact ⟨m, Finset.mem_insert_of_mem hm, fun b hb hbm => by rcases Finset.mem_insert.mp hb with rfl | hbs; exact hlt; exact hmin b hbs hbm⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
        exact ⟨x, Finset.mem_singleton_self x, fun b hb hbx => absurd (Finset.mem_singleton.mp hb) hbx⟩
  rcases hex B Finset.Subset.rfl hB with ⟨a, ha, hmin⟩
  refine ⟨a, ⟨ha, hmin⟩, fun a' ⟨ha', hmin'⟩ => ?_⟩; by_contra hne
  exact unwrappedLt_irrefl a (unwrappedLt_trans_of_small
    (by have := hdiam a ha a' ha'; have := hdiam a' ha' a ha; rw [ResetGeom.torusL1Dist_self]; omega)
    (hmin a' ha' hne) (hmin' a ha (Ne.symm hne)))

/-- Deterministic locally-unwrapped lexicographic anchor of a small component `B ⊆ Torus3D L`. -/
def unwrappedAnchor {L : ℕ} [NeZero L] (B : Finset (Torus3D L)) : Torus3D L :=
  if h : ∃ a : Torus3D L, a ∈ B ∧ ∀ b ∈ B, b ≠ a → unwrappedLt L a b then Classical.choose h else 0

theorem unwrappedAnchor_spec {L : ℕ} [NeZero L] (B : Finset (Torus3D L))
    (hB : B.Nonempty) (hdiam : ∀ u ∈ B, ∀ v ∈ B, 3 * ResetGeom.torusL1Dist L u v < L) :
    unwrappedAnchor B ∈ B ∧ ∀ b ∈ B, b ≠ unwrappedAnchor B → unwrappedLt L (unwrappedAnchor B) b := by
  have hex := (exists_unique_unwrappedMin B hB hdiam).exists
  unfold unwrappedAnchor; rw [dite_eq_left hex]; exact Classical.choose_spec hex

/-- **Strict Translation Equivariance of `unwrappedAnchor`**:
`unwrappedAnchor (B.image (· + h)) = unwrappedAnchor B + h` for every torus shift `h`. -/
theorem unwrappedAnchor_translate {L : ℕ} [NeZero L] (B : Finset (Torus3D L)) (h : Torus3D L)
    (hB : B.Nonempty) (hdiam : ∀ u ∈ B, ∀ v ∈ B, 3 * ResetGeom.torusL1Dist L u v < L) :
    unwrappedAnchor (B.image (· + h)) = unwrappedAnchor B + h := by
  have hB' : (B.image (· + h)).Nonempty := hB.image _
  have hdiam' : ∀ u ∈ B.image (· + h), ∀ v ∈ B.image (· + h), 3 * ResetGeom.torusL1Dist L u v < L := fun u hu v hv => by
    rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩; rcases Finset.mem_image.mp hv with ⟨v₀, hv₀, rfl⟩
    rw [torusL1Dist_translate]; exact hdiam u₀ hu₀ v₀ hv₀
  have hspec := unwrappedAnchor_spec B hB hdiam
  exact (exists_unique_unwrappedMin (B.image (· + h)) hB' hdiam').unique (unwrappedAnchor_spec (B.image (· + h)) hB' hdiam')
    ⟨Finset.mem_image_of_mem _ hspec.1, fun b hb hne => by
      rcases Finset.mem_image.mp hb with ⟨b₀, hb₀, rfl⟩
      rw [unwrappedLt_translate]; exact hspec.2 b₀ hb₀ (fun heq => hne (by rw [heq]))⟩

/-! ### 2C. Zero-Class Cut Box Geometry & Separation -/

/-- `ℓ¹`-neighborhood of radius `R` around a finite set `B ⊆ Torus3D L`. -/
def l1Nbhd (L : ℕ) [NeZero L] (B : Finset (Torus3D L)) (R : ℕ) : Finset (Torus3D L) :=
  Finset.univ.filter (fun x => ∃ b ∈ B, ResetGeom.torusL1Dist L x b ≤ R)

/-- Enlargement of `S` by all zero-distance classes of `collapsedDist L T` meeting `S`. -/
def zeroClassPad (L : ℕ) [NeZero L] (T S : Finset (Torus3D L)) : Finset (Torus3D L) :=
  Finset.univ.filter (fun x => ∃ y ∈ S, ResetGeom.collapsedDist L T x y = 0)

/-- Enlarged clearing cut box `Q(B)` = zero-class padding of the `R_inner` neighborhood of `B`. -/
def clearingCutBox (L : ℕ) [NeZero L] (T B : Finset (Torus3D L)) (R_inner : ℕ) : Finset (Torus3D L) :=
  zeroClassPad L T (l1Nbhd L B R_inner)

/-- Monotonicity of collapsed path length under shrinking the terminal set. -/
lemma collapsedLenNat_mono_subset {V : Type*} [DecidableEq V] {T₁ T₂ : Finset V} (hsub : T₁ ⊆ T₂) :
    ∀ p : List V, ResetGeom.collapsedLenNat T₂ p ≤ ResetGeom.collapsedLenNat T₁ p
  | [] => le_rfl
  | [_] => le_rfl
  | x :: y :: rest => by
    unfold ResetGeom.collapsedLenNat
    have hih := collapsedLenNat_mono_subset hsub (y :: rest)
    by_cases h1 : x ∈ T₁ ∨ y ∈ T₁
    · have h2 : x ∈ T₂ ∨ y ∈ T₂ := h1.imp (fun h => hsub h) (fun h => hsub h)
      simp only [h1, h2, ↓reduceIte]; omega
    · split_ifs <;> omega

/-- Monotonicity of `collapsedDist` under shrinking the terminal set. -/
theorem collapsedDist_mono_subset {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    {T₁ T₂ : Finset (Torus3D L)} (hsub : T₁ ⊆ T₂) (x y : Torus3D L) :
    ResetGeom.collapsedDist L T₂ x y ≤ ResetGeom.collapsedDist L T₁ x y := by
  obtain ⟨p, hp, hplen⟩ := ResetGeom.exists_path_eq_collapsedDistNat hL T₁ x y
  unfold ResetGeom.collapsedDist
  exact_mod_cast (ResetGeom.collapsedDistNat_le_of_path T₂ hp).trans
    ((collapsedLenNat_mono_subset hsub p).trans hplen.le)

lemma subset_zeroClassPad {L : ℕ} [NeZero L] (T S : Finset (Torus3D L)) :
    S ⊆ zeroClassPad L T S := fun x hx =>
  Finset.mem_filter.mpr ⟨Finset.mem_univ x, x, hx, ResetGeom.collapsedDist_self L T x⟩

lemma l1Nbhd_subset_clearingCutBox {L : ℕ} [NeZero L] (T B : Finset (Torus3D L)) (R_inner : ℕ) :
    l1Nbhd L B R_inner ⊆ clearingCutBox L T B R_inner :=
  subset_zeroClassPad T (l1Nbhd L B R_inner)

lemma core_subset_clearingCutBox {L : ℕ} [NeZero L] (T B : Finset (Torus3D L)) (R_inner : ℕ) :
    B ⊆ clearingCutBox L T B R_inner := fun b hb =>
  l1Nbhd_subset_clearingCutBox T B R_inner
    (Finset.mem_filter.mpr ⟨Finset.mem_univ b, b, hb, by rw [ResetGeom.torusL1Dist_self]; omega⟩)

/-- **No Cut Edge Touches a Terminal**:
Every neighbor `w` of a terminal site `x ∈ Q(B) ∩ T` also belongs to `Q(B)`. Equivalently,
every boundary edge `(u, w)` leaving `Q(B)` has BOTH endpoints outside `T` (active-active)! -/
theorem clearingCutBox_no_cut_term {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (T B : Finset (Torus3D L)) (R_inner : ℕ) :
    (∀ x ∈ clearingCutBox L T B R_inner, x ∈ T → ∀ w : Torus3D L, ResetGeom.torusAdj L x w →
      w ∈ clearingCutBox L T B R_inner) ∧
    (∀ u ∈ clearingCutBox L T B R_inner, ∀ w ∉ clearingCutBox L T B R_inner,
      ResetGeom.torusAdj L u w → u ∉ T ∧ w ∉ T) := by
  have h1 : ∀ x ∈ clearingCutBox L T B R_inner, x ∈ T → ∀ w : Torus3D L, ResetGeom.torusAdj L x w →
      w ∈ clearingCutBox L T B R_inner := by
    intro x hx hxT w hadj
    rcases (Finset.mem_filter.mp hx).2 with ⟨y, hy, hxy0⟩
    have hwx0 : ResetGeom.collapsedDist L T w x = 0 := by
      rw [ResetGeom.collapsedDist_comm hL]
      exact ResetGeom.collapsedDist_eq_zero_of_adj_terminal T hadj (Or.inl hxT)
    have hwy0 : ResetGeom.collapsedDist L T w y = 0 :=
      le_antisymm (by linarith [ResetGeom.collapsedDist_triangle hL T w x y, hwx0, hxy0])
        (ResetGeom.collapsedDist_nonneg L T w y)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, y, hy, hwy0⟩
  refine ⟨h1, fun u hu w hw hadj => ⟨fun huT => hw (h1 u hu huT w hadj), fun hwT => ?_⟩⟩
  rcases (Finset.mem_filter.mp hu).2 with ⟨y, hy, huy0⟩
  have hwu0 : ResetGeom.collapsedDist L T w u = 0 :=
    ResetGeom.collapsedDist_eq_zero_of_adj_terminal T ((ResetGeom.torusAdj_comm L u w).mp hadj) (Or.inl hwT)
  have hwy0 : ResetGeom.collapsedDist L T w y = 0 :=
    le_antisymm (by linarith [ResetGeom.collapsedDist_triangle hL T w u y, hwu0, huy0])
      (ResetGeom.collapsedDist_nonneg L T w y)
  exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, y, hy, hwy0⟩)

/-- **Zero-Class Padding Radius Bound**:
Under collapsed metric `(B)`, every site `x ∈ Q(B)` lies within `R_inner + ⌊2 B_met⌋` of `B`. -/
theorem clearingCutBox_pad_radius {L : ℕ} [NeZero L]
    (T B : Finset (Torus3D L)) (R_inner : ℕ) {B_met : ℝ}
    (hmetric : ∀ x y : Torus3D L,
      (ResetGeom.torusL1Dist L x y : ℝ) / 2 - B_met ≤ ResetGeom.collapsedDist L T x y) :
    ∀ x ∈ clearingCutBox L T B R_inner,
      ∃ b ∈ B, ResetGeom.torusL1Dist L x b ≤ R_inner + Nat.floor (2 * B_met) := by
  intro x hx
  rcases (Finset.mem_filter.mp hx).2 with ⟨y, hy, hxy0⟩
  rcases (Finset.mem_filter.mp hy).2 with ⟨b, hb, hyb⟩
  have hxy_real : (ResetGeom.torusL1Dist L x y : ℝ) ≤ 2 * B_met := by linarith [hmetric x y, hxy0]
  have hxy_nat : ResetGeom.torusL1Dist L x y ≤ Nat.floor (2 * B_met) :=
    Nat.le_floor hxy_real
  have htri := ResetGeom.torusL1Dist_triangle L x y b
  exact ⟨b, hb, by omega⟩

/-- **Inner-Region Distance to Cut Boundary**:
Every site `x` within `r_in` of `B` has `ℓ¹`-distance at least `R_inner - r_in - 1` from every
boundary site `u ∈ Q(B)` adjacent to some `w ∉ Q(B)`. -/
theorem clearingCutBox_inner_dist_to_bdy {L : ℕ} [NeZero L]
    (T B : Finset (Torus3D L)) (R_inner r_in : ℕ)
    {x : Torus3D L} (hx : ∃ b ∈ B, ResetGeom.torusL1Dist L x b ≤ r_in)
    {u : Torus3D L} (hu_bdy : ∃ w ∉ clearingCutBox L T B R_inner, ResetGeom.torusAdj L u w) :
    R_inner ≤ ResetGeom.torusL1Dist L x u + r_in + 1 := by
  rcases hx with ⟨b, hb, hxb⟩
  rcases hu_bdy with ⟨w, hwQ, hadj⟩
  have hwb : R_inner < ResetGeom.torusL1Dist L w b := by
    by_contra hle; push Not at hle
    exact hwQ (l1Nbhd_subset_clearingCutBox T B R_inner
      (Finset.mem_filter.mpr ⟨Finset.mem_univ w, b, hb, hle⟩))
  have htri1 := ResetGeom.torusL1Dist_triangle L w u b
  have htri2 := ResetGeom.torusL1Dist_triangle L u x b
  have hwu : ResetGeom.torusL1Dist L w u = 1 := (ResetGeom.torusAdj_comm L u w).mp hadj
  rw [ResetGeom.torusL1Dist_comm L u x] at htri2
  omega

/-- **Cardinality and Diameter Bounds for `clearingCutBox`**. -/
theorem clearingCutBox_card_and_diam {L : ℕ} [NeZero L]
    (T B : Finset (Torus3D L)) (R_inner R_pad D_core : ℕ)
    (hpad : ∀ x ∈ clearingCutBox L T B R_inner, ∃ b ∈ B, ResetGeom.torusL1Dist L x b ≤ R_pad)
    (hdiam : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ResetGeom.torusL1Dist L b₁ b₂ ≤ D_core) :
    (clearingCutBox L T B R_inner).card ≤ B.card * (2 * R_pad + 1) ^ 3 ∧
    (∀ x ∈ clearingCutBox L T B R_inner, ∀ y ∈ clearingCutBox L T B R_inner,
      ResetGeom.torusL1Dist L x y ≤ 2 * R_pad + D_core) := by
  constructor
  · have hsub : clearingCutBox L T B R_inner ⊆
        B.biUnion (fun b => Finset.univ.filter (fun x : Torus3D L => ResetGeom.torusL1Dist L b x ≤ R_pad)) := by
      intro x hx; rcases hpad x hx with ⟨b, hb, hxb⟩
      rw [ResetGeom.torusL1Dist_comm] at hxb
      exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxb⟩⟩
    calc (clearingCutBox L T B R_inner).card
        ≤ (B.biUnion _).card := Finset.card_le_card hsub
      _ ≤ ∑ b ∈ B, (Finset.univ.filter (fun x : Torus3D L => ResetGeom.torusL1Dist L b x ≤ R_pad)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ B, (2 * R_pad + 1) ^ 3 :=
          Finset.sum_le_sum fun b _ => ResetGeom.card_torus_l1_ball_le b R_pad
      _ = B.card * (2 * R_pad + 1) ^ 3 := by simp
  · intro x hx y hy
    rcases hpad x hx with ⟨b₁, hb₁, hxb₁⟩
    rcases hpad y hy with ⟨b₂, hb₂, hyb₂⟩
    have h1 := ResetGeom.torusL1Dist_triangle L x b₁ y
    have h2 := ResetGeom.torusL1Dist_triangle L b₁ b₂ y
    have h12 := hdiam b₁ hb₁ b₂ hb₂
    rw [ResetGeom.torusL1Dist_comm L b₂ y] at h2
    omega

/-- **No Other Pending Site Inside `Q(B)`**:
When `R_pad ≤ R_conn`, every pending site inside `clearingCutBox L T B R_inner` belongs to `B`. -/
theorem clearingCutBox_no_other_pending {L : ℕ} [NeZero L]
    (S T : Finset (Torus3D L)) (R_conn R_inner R_pad : ℕ)
    {B : Finset (Torus3D L)} (hB : B ∈ pendComponents S R_conn)
    (hpad : ∀ x ∈ clearingCutBox L T B R_inner, ∃ b ∈ B, ResetGeom.torusL1Dist L x b ≤ R_pad)
    (hR : R_pad ≤ R_conn) :
    ∀ x ∈ clearingCutBox L T B R_inner, x ∈ S → x ∈ B := by
  intro x hx hxS
  rcases hpad x hx with ⟨b, hb, hxb⟩
  rcases Finset.mem_image.mp hB with ⟨x₀, _, rfl⟩
  have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
  have hconn_0b : pendConn S R_conn x₀ b := (Finset.mem_filter.mp hb).2
  have hconn_bx : pendConn S R_conn b x :=
    Relation.ReflTransGen.single ⟨hbS, hxS, by rw [ResetGeom.torusL1Dist_comm]; omega⟩
  exact Finset.mem_filter.mpr ⟨hxS, pendConn_trans hconn_0b hconn_bx⟩

/-- **Disjointness & `> R_conn - 2 R_pad` Separation of Enlarged Clearing Boxes**:
Directly wires `pendComponents_pairwise_separated` into `SweepCommit.clearing_boxes_disjoint`! -/
theorem clearingCutBoxes_disjoint_and_separated {L : ℕ} [NeZero L]
    (S T : Finset (Torus3D L)) (R_conn R_inner R_pad : ℕ)
    (hmargin : 2 * R_pad ≤ R_conn)
    (hpad : ∀ B ∈ pendComponents S R_conn,
      ∀ u ∈ clearingCutBox L T B R_inner, ∃ x ∈ B, ResetGeom.torusL1Dist L u x ≤ R_pad) :
    (∀ B₁ ∈ pendComponents S R_conn, ∀ B₂ ∈ pendComponents S R_conn, B₁ ≠ B₂ →
      ∀ u ∈ clearingCutBox L T B₁ R_inner, ∀ v ∈ clearingCutBox L T B₂ R_inner,
        R_conn - 2 * R_pad < ResetGeom.torusL1Dist L u v) ∧
    (∀ B₁ ∈ pendComponents S R_conn, ∀ B₂ ∈ pendComponents S R_conn, B₁ ≠ B₂ →
      Disjoint (clearingCutBox L T B₁ R_inner) (clearingCutBox L T B₂ R_inner)) := by
  let I := {B // B ∈ pendComponents S R_conn}
  have hdisj := SweepCommit.clearing_boxes_disjoint
    (dist := ResetGeom.torusL1Dist L) (ResetGeom.torusL1Dist_comm L)
    (ResetGeom.torusL1Dist_triangle L) (ResetGeom.torusL1Dist_self L)
    (cores := fun c : I => c.1) (boxes := fun c : I => clearingCutBox L T c.1 R_inner)
    R_conn R_pad
    (fun a b hab => (pendComponents_pairwise_separated S R_conn a.2 b.2 (fun h => hab (Subtype.ext h))).1)
    (fun a => hpad a.1 a.2) hmargin
  exact ⟨fun B₁ h1 B₂ h2 hne => hdisj.1 ⟨B₁, h1⟩ ⟨B₂, h2⟩ (fun h => hne (congrArg Subtype.val h)),
    fun B₁ h1 B₂ h2 hne => hdisj.2 ⟨B₁, h1⟩ ⟨B₂, h2⟩ (fun h => hne (congrArg Subtype.val h))⟩

/-! ### 2D. Concrete `StageState.HeatBoxInput H.L` Construction & `< t^{4900}` Cut-Box Transfer -/

/-- Concrete `StageState.HeatBoxInput H.L` builder for any eligible small snapshot component `B`
at a clearing stage `st.stage ≤ H.J_clear`. -/
def mkHeatBoxInput (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool) (st : GlobalStageState H.L)
    (hleg : LegalStageBoundary P H η st) (hclear : st.stage ≤ H.J_clear) (A_bound : ℝ) (hA_ge1 : 1 ≤ A_bound) (B0 R_conn R_inner R_pad : ℕ)
    (B : Finset (Torus3D H.L)) (hB_mem : B ∈ eligibleSmallComponents st R_conn)
    (hpad : ∀ x ∈ clearingCutBox H.L st.terminalSet B R_inner, ∃ b ∈ B, ResetGeom.torusL1Dist H.L x b ≤ R_pad)
    (hQ_card_le : ((B.card * (2 * R_pad + 1) ^ 3 : ℕ) : ℝ) ≤ st.t ^ (-30 : ℝ)) : HeatBoxInput H.L where
  t := st.t; t_f := H.clock H.m; lam := H.lam; A_bound := A_bound; B0 := B0
  Q := clearingCutBox H.L st.terminalSet B R_inner; B := B; A0 := clearingCutBox H.L st.terminalSet B R_inner ∩ st.activeSet
  y0 := st.storedDiag; b_ext := fun x => (st.site x).a; r_ext := fun x => (st.site x).rStored
  ht_pos := hleg.t_eq ▸ H.clock_pos st.stage; htf_nn := (H.clock_pos H.m).le
  htf_le_sq := by rw [hleg.t_eq]; exact H.clock_final_le_sq_of_le_J hclear
  ht_le_lam := by
    rw [hleg.t_eq, H.lam_sq]; unfold HorizonConfig.clock Replay.clockM
    have hqpow : P.q ^ st.stage ≤ 1 := pow_le_one₀ P.hq0.le P.hq_lt1.le
    have hlam_nn : 0 ≤ Replay.lambdaSq P.σ P.q H.m := Replay.lambdaSq_nonneg P.hq0 P.hq_lt1 H.hm_pos
    nlinarith
  hA_ge1 := hA_ge1; hB_ne := pendComponents_nonempty (Finset.mem_filter.mp hB_mem).1
  hB_sub_A0 := fun b hb => Finset.mem_inter.mpr ⟨core_subset_clearingCutBox st.terminalSet B R_inner hb,
    st.pendingSet_subset_activeSet (pendComponents_subset (Finset.mem_filter.mp hB_mem).1 hb)⟩
  hA0_sub_Q := Finset.inter_subset_left
  hQ_card := (Nat.cast_le.mpr (clearingCutBox_card_and_diam st.terminalSet B R_inner R_pad (3 * H.L) hpad (fun b₁ _ b₂ _ => by
    unfold ResetGeom.torusL1Dist; rw [Fin.sum_univ_three]
    have h0 : ResetGeom.zmodDist (b₁ 0) (b₂ 0) < H.L := lt_of_le_of_lt (min_le_left _ _) (ZMod.val_lt _)
    have h1 : ResetGeom.zmodDist (b₁ 1) (b₂ 1) < H.L := lt_of_le_of_lt (min_le_left _ _) (ZMod.val_lt _)
    have h2 : ResetGeom.zmodDist (b₁ 2) (b₂ 2) < H.L := lt_of_le_of_lt (min_le_left _ _) (ZMod.val_lt _)
    omega)).1).trans hQ_card_le
  hB_card := (Finset.mem_filter.mp hB_mem).2
  κ := H.κ

/-- **Unconditional Real-Energy Invertibility of the Clearing Cut-Box Operator**. -/
theorem clearingCutBox_invertible (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool) (st : GlobalStageState H.L)
    (hleg : LegalStageBoundary P H η st) (B : Finset (Torus3D H.L)) (R_inner : ℕ)
    (hL_met : 4 * (Nat.ceil (2 * (P.C_met * st.t ^ (-(103 / 100 : ℝ)))) + 2) + 2 < H.L) (hprec_lt : st.t ^ (5000 : ℕ) < P.c_r) :
    IsUnit (ResetGeom.cutSchrodingerMat H.L (clearingCutBox H.L st.terminalSet B R_inner) st.storedDiag st.E).det := by
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  have ht_pos : 0 < st.t := hleg.t_eq ▸ H.clock_pos st.stage
  refine ResetGeom.cut_hamiltonian_invertible_real_energy (clearingCutBox H.L st.terminalSet B R_inner) st.terminalSet st.storedDiag st.E hL_met
    (clearingCutBox_no_cut_term hL3 st.terminalSet B R_inner).1 ?_ ?_ (fun x z => by have := hleg.collapsed_metric x z; linarith)
  · intro x _ hxT; simp [GlobalStageState.storedDiag, (Finset.mem_filter.mp hxT).2]
  · intro x _ hxT
    have hxA : x ∈ st.activeSet := by rw [st.terminalSet_eq_compl_activeSet] at hxT; simpa using hxT
    have hne : (st.site x).kind ≠ .terminal := (Finset.mem_filter.mp hxA).2
    have hrim : 0 < (st.site x).rStored.im := by
      have hdiff := (abs_le.mp ((Complex.abs_im_le_norm _).trans (hleg.stored_prec x hxA))).1
      simp only [Complex.sub_im] at hdiff; linarith [(hleg.r_bounds x hxA).1, hprec_lt]
    unfold GlobalStageState.storedDiag
    cases hk : (st.site x).kind
    · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero]; nlinarith
    · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero]; nlinarith
    · exact absurd hk hne

/-- **Cut-Box `t^{4900}` Entry Transfer**: combines `globalStageState_cut_row_diff_le`
and `cut_block_opNorm_t4900` on `Q = clearingCutBox`. -/
theorem clearingCutBox_entry_and_prefix_transfer (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool) (st : GlobalStageState H.L)
    (hleg : LegalStageBoundary P H η st) (B : Finset (Torus3D H.L)) (R_inner : ℕ) (Q_in : Finset (Torus3D H.L))
    (hQin_sub : Q_in ⊆ clearingCutBox H.L st.terminalSet B R_inner ∩ st.activeSet)
    (RHat : Matrix {k // k ∈ clearingCutBox H.L st.terminalSet B R_inner} {k // k ∈ clearingCutBox H.L st.terminalSet B R_inner} ℂ)
    {α d_cut ε_row : ℝ} (hα : 0 ≤ α) (hε_row : 0 ≤ ε_row)
    (hRHat : RHat * Traces.submat ((-Operator.torusAdj3D H.L) - (st.E : ℂ) • 1 - Matrix.diagonal (fun k => -st.storedDiag k))
      (clearingCutBox H.L st.terminalSet B R_inner) (clearingCutBox H.L st.terminalSet B R_inner) = 1)
    (ρ : {k // k ∈ Q_in} → {k // k ∈ clearingCutBox H.L st.terminalSet B R_inner} → ℝ)
    (hρ_bdy : ∀ i : {k // k ∈ Q_in}, ∀ k : {u // u ∈ clearingCutBox H.L st.terminalSet B R_inner},
      (∃ j ∉ clearingCutBox H.L st.terminalSet B R_inner, ResetGeom.torusAdj H.L k.1 j) → d_cut ≤ ρ i k)
    (hdecay : ∀ i : {k // k ∈ Q_in}, let Q := clearingCutBox H.L st.terminalSet B R_inner
      Traces.vecNorm (fun k : {u // u ∈ Q ∩ st.activeSet} => (Real.exp (α * ρ i ⟨k.1, (Finset.mem_inter.mp k.2).1⟩) : ℂ) *
        RHat ⟨i.1, (Finset.mem_inter.mp (hQin_sub i.2)).1⟩ ⟨k.1, (Finset.mem_inter.mp k.2).1⟩) ≤
      2 * Traces.vecNorm (fun k : {u // u ∈ Q ∩ st.activeSet} => RHat ⟨i.1, (Finset.mem_inter.mp (hQin_sub i.2)).1⟩ ⟨k.1, (Finset.mem_inter.mp k.2).1⟩))
    (hrow_bd : ∀ i : {k // k ∈ Q_in}, let Q := clearingCutBox H.L st.terminalSet B R_inner
      let RHatExt : Torus3D H.L → ℂ := fun j => if hj : j ∈ Q then RHat ⟨i.1, (Finset.mem_inter.mp (hQin_sub i.2)).1⟩ ⟨j, hj⟩ else 0
      (st.t * P.c_r)⁻¹ * (st.t ^ (5001 : ℕ) + 12 * Real.exp (-(α * d_cut))) * Traces.vecNorm (fun j : {u // u ∈ st.activeSet} => RHatExt j.1) ≤ ε_row)
    (hblock_small : Real.sqrt (Q_in.card : ℝ) * ε_row ≤ st.t ^ (4900 : ℕ)) :
    let Q := clearingCutBox H.L st.terminalSet B R_inner
    let G0Hat : Matrix (Torus3D H.L) (Torus3D H.L) ℂ := fun i j => if hi : i ∈ Q then if hj : j ∈ Q then RHat ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
    (∀ i ∈ Q_in, Traces.vecNorm (fun j : {u // u ∈ st.activeSet} => G0Hat i j.1 - st.fullRes i j.1) ≤ ε_row) ∧
    Traces.OpNormLe (Traces.submat (G0Hat - st.fullRes) Q_in Q_in) (st.t ^ (4900 : ℕ)) := by
  intro Q G0Hat; have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  have ht_pos : 0 < st.t := hleg.t_eq ▸ H.clock_pos st.stage
  have hcut_act : ∀ k ∈ Q, ∀ j ∉ Q, ResetGeom.torusAdj H.L k j → k ∈ st.activeSet ∧ j ∈ st.activeSet := fun k hk j hj hadj => by
    obtain ⟨hkT, hjT⟩ := (clearingCutBox_no_cut_term hL3 st.terminalSet B R_inner).2 k hk j hj hadj
    rw [st.terminalSet_eq_compl_activeSet] at hkT hjT; exact ⟨by simpa using hkT, by simpa using hjT⟩
  have hrow_all : ∀ i ∈ Q_in, Traces.vecNorm (fun j : {u // u ∈ st.activeSet} => G0Hat i j.1 - st.fullRes i j.1) ≤ ε_row := fun i hi => by
    have hiQ : i ∈ Q := (Finset.mem_inter.mp (hQin_sub hi)).1
    have hdiff := globalStageState_cut_row_diff_le hL3 st Q RHat ht_pos P.hcr_pos hα
      (fun k hk => (hleg.r_bounds k hk).1) hleg.stored_prec hleg.inv_right hleg.inv_left hRHat hcut_act ⟨i, hiQ⟩ (ρ ⟨i, hi⟩) (hρ_bdy ⟨i, hi⟩) (hdecay ⟨i, hi⟩)
    have heq : (fun j : {u // u ∈ st.activeSet} => G0Hat i j.1 - st.fullRes i j.1) =
        (fun j : {u // u ∈ st.activeSet} => (if hj : j.1 ∈ Q then RHat ⟨i, hiQ⟩ ⟨j.1, hj⟩ else 0) - st.fullRes i j.1) := funext fun j => by simp [G0Hat, hiQ]
    rw [heq]; exact hdiff.trans (hrow_bd ⟨i, hi⟩)
  refine ⟨hrow_all, cut_block_opNorm_t4900 st.fullRes G0Hat Q_in hε_row (fun i hi => ?_) hblock_small⟩
  have hsub_sq : Traces.vecNormSq (fun j : {u // u ∈ Q_in} => G0Hat i j.1 - st.fullRes i j.1) ≤
      Traces.vecNormSq (fun j : {u // u ∈ st.activeSet} => G0Hat i j.1 - st.fullRes i j.1) := by
    unfold Traces.vecNormSq; let f : Torus3D H.L → ℝ := fun x => ‖G0Hat i x - st.fullRes i x‖ ^ 2
    rw [Finset.sum_coe_sort Q_in f, Finset.sum_coe_sort st.activeSet f]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_inter.mp (hQin_sub hx)).2) (fun _ _ _ => sq_nonneg _)
  exact (Real.sqrt_le_sqrt hsub_sq).trans (hrow_all i hi)

/-- **Post-Entry Woodbury `t^{4500}` Transfer on Clearing Cut Boxes**. -/
theorem clearingCutBox_woodbury_prefix_t4500 {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (G₀ G₀Hat G GHat : Matrix Ω Ω ℂ) (S : Finset Ω) (D_S D_SHat M_inv : Matrix {i // i ∈ S} {i // i ∈ S} ℂ)
    {t C_G B_D C_D K : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hCG : 1 ≤ C_G) (hBD : 1 ≤ B_D) (hCD : 1 ≤ C_D) (hK0 : 1 ≤ K) (hK_ub : K ≤ t ^ (-100 : ℝ))
    (hG₀ : Traces.OpNormLe G₀ (C_G / t)) (hG₀Hat : Traces.OpNormLe G₀Hat (C_G / t)) (hdG_cut : Traces.OpNormLe (G₀Hat - G₀) (t ^ (4900 : ℕ)))
    (hD : Traces.OpNormLe D_S B_D) (hDHat : Traces.OpNormLe D_SHat B_D) (hdD : Traces.OpNormLe (D_SHat - D_S) (C_D * t ^ (5000 : ℕ)))
    (hres : (1 + G₀ * SweepCommit.embedBlock S D_S) * G = G₀) (hresHat : (1 + G₀Hat * SweepCommit.embedBlock S D_SHat) * GHat = G₀Hat)
    (hM : (1 + Traces.submat G₀ S S * D_S) * M_inv = 1) (hK : Traces.OpNormLe M_inv K) (ht_small : 20 * C_G ^ 3 * B_D ^ 2 * C_D * t ^ (198 : ℕ) ≤ 1) :
    ∃ MHat_inv : Matrix {i // i ∈ S} {i // i ∈ S} ℂ,
      (1 + Traces.submat G₀Hat S S * D_SHat) * MHat_inv = 1 ∧ Traces.OpNormLe MHat_inv (2 * K) ∧ Traces.OpNormLe (GHat - G) (t ^ (4500 : ℕ)) :=
  woodbury_prefix_t4500_transfer G₀ G₀Hat G GHat S D_S D_SHat M_inv ht0 ht1 hCG hBD hCD hK0 hK_ub hG₀ hG₀Hat
    (Traces.opNormLe_mono hdG_cut (by linarith [pow_nonneg ht0.le 4900])) hD hDHat hdD hres hresHat hM hK ht_small

end SnapshotComponentsAndCutBoxes

/-!
================================================================================
## Section 3: Simultaneous Multi-Block Commit of Separated Cleared Components

================================================================================
-/

section SimultaneousMultiBlockCommit

open Classical

/-! ### 3A. Post-Commit Global State & Exact Survivor Structural Invariants -/

/-- Apply simultaneous terminal installation on `V_del` (union of all cleared `B_c ∪ T_ext c`)
and pending retention on `failPending` (failed/contacted sites), leaving all surviving active
sites numerically unchanged. -/
def applySimultaneousCommit {L : ℕ} [NeZero L]
    (st : GlobalStageState L) (σ : ℝ) (η : Torus3D L → Bool)
    (V_del failPending : Finset (Torus3D L)) : GlobalStageState L where
  stage := st.stage
  t := st.t
  t0 := st.t0
  E := st.E
  site := fun x =>
    if x ∈ V_del then
      { (st.site x) with kind := .terminal, a := σ * Anderson3D.signVal (η x), pending := false }
    else if x ∈ failPending then
      { (st.site x) with pending := true }
    else st.site x

lemma applySimultaneousCommit_activeSet {L : ℕ} [NeZero L]
    (st : GlobalStageState L) (σ : ℝ) (η : Torus3D L → Bool)
    (V_del failPending : Finset (Torus3D L)) :
    (applySimultaneousCommit st σ η V_del failPending).activeSet = st.activeSet \ V_del := by
  ext x; simp only [GlobalStageState.activeSet, applySimultaneousCommit, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_sdiff]
  by_cases hxV : x ∈ V_del
  · simp [hxV]
  · by_cases hxF : x ∈ failPending <;> simp [hxV, hxF]

lemma applySimultaneousCommit_terminalSet {L : ℕ} [NeZero L]
    (st : GlobalStageState L) (σ : ℝ) (η : Torus3D L → Bool)
    (V_del failPending : Finset (Torus3D L)) :
    (applySimultaneousCommit st σ η V_del failPending).terminalSet = st.terminalSet ∪ V_del := by
  ext x; simp only [GlobalStageState.terminalSet, applySimultaneousCommit, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_union]
  by_cases hxV : x ∈ V_del
  · simp [hxV]
  · by_cases hxF : x ∈ failPending <;> simp [hxV, hxF]

lemma applySimultaneousCommit_site_surv {L : ℕ} [NeZero L]
    (st : GlobalStageState L) (σ : ℝ) (η : Torus3D L → Bool)
    (V_del failPending : Finset (Torus3D L))
    {x : Torus3D L} (hx : x ∈ (applySimultaneousCommit st σ η V_del failPending).activeSet) :
    let st' := applySimultaneousCommit st σ η V_del failPending
    x ∈ st.activeSet ∧ x ∉ V_del ∧
      (st'.site x).kind = (st.site x).kind ∧
      (st'.site x).a = (st.site x).a ∧
      (st'.site x).ℓ = (st.site x).ℓ ∧
      (st'.site x).rExact = (st.site x).rExact ∧
      (st'.site x).rStored = (st.site x).rStored := by
  rw [applySimultaneousCommit_activeSet, Finset.mem_sdiff] at hx
  refine ⟨hx.1, hx.2, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [applySimultaneousCommit]; rw [ite_eq_right hx.2]; split_ifs <;> rfl)

lemma applySimultaneousCommit_siteA_surv {L : ℕ} [NeZero L]
    (st : GlobalStageState L) (σ : ℝ) (η : Torus3D L → Bool)
    (V_del failPending : Finset (Torus3D L))
    {x : Torus3D L} (hx : x ∈ (applySimultaneousCommit st σ η V_del failPending).activeSet) :
    (applySimultaneousCommit st σ η V_del failPending).siteA x = st.siteA x := by
  have hs := applySimultaneousCommit_site_surv st σ η V_del failPending hx
  unfold GlobalStageState.siteA
  rw [hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1]; rfl

lemma applySimultaneousCommit_siteP_surv {L : ℕ} [NeZero L]
    (st : GlobalStageState L) (σ : ℝ) (η : Torus3D L → Bool)
    (V_del failPending : Finset (Torus3D L))
    {x : Torus3D L} (hx : x ∈ (applySimultaneousCommit st σ η V_del failPending).activeSet) :
    (applySimultaneousCommit st σ η V_del failPending).siteP x = st.siteP x := by
  have hs := applySimultaneousCommit_site_surv st σ η V_del failPending hx
  unfold GlobalStageState.siteP
  rw [hs.2.2.2.2.2.1, applySimultaneousCommit_siteA_surv st σ η V_del failPending hx]

/-- Exact post-commit lag identity when the pre-commit state is at exact reset (`st.siteU x = 0`):
`st_comm.siteU x = st.siteA x * (st_comm.fullRes x x - st.fullRes x x)` for BOTH coupled and
auxiliary survivors. -/
lemma applySimultaneousCommit_siteU_surv {L : ℕ} [NeZero L]
    (st : GlobalStageState L) (σ : ℝ) (η : Torus3D L → Bool)
    (V_del failPending : Finset (Torus3D L))
    {x : Torus3D L} (hx : x ∈ (applySimultaneousCommit st σ η V_del failPending).activeSet)
    (hU0 : st.siteU x = 0) :
    (applySimultaneousCommit st σ η V_del failPending).siteU x =
      st.siteA x * ((applySimultaneousCommit st σ η V_del failPending).fullRes x x - st.fullRes x x) := by
  have hs := applySimultaneousCommit_site_surv st σ η V_del failPending hx
  unfold GlobalStageState.siteU at hU0 ⊢; unfold GlobalStageState.siteA
  rw [hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1]
  change (if (st.site x).kind = .coupled then
      Replay.U_coupled (st.site x).a st.t (st.site x).rExact
        ((applySimultaneousCommit st σ η V_del failPending).fullRes x x)
    else Replay.U_aux (st.site x).ℓ (st.site x).rExact
        ((applySimultaneousCommit st σ η V_del failPending).fullRes x x)) = _
  by_cases hk : (st.site x).kind = .coupled
  · rw [ite_eq_left hk] at hU0 ⊢; rw [ite_eq_left hk]
    unfold Replay.U_coupled at hU0 ⊢
    linear_combination hU0
  · rw [ite_eq_right hk] at hU0 ⊢; rw [ite_eq_right hk]
    unfold Replay.U_aux at hU0 ⊢
    linear_combination hU0

/-- Preservation of all structural & compact coordinate invariants under `applySimultaneousCommit`. -/
theorem applySimultaneousCommit_preserves_coords (P : ScaleParams) (H : HorizonConfig P)
    (η : Torus3D H.L → Bool) (st : GlobalStageState H.L) (hleg : LegalStageBoundary P H η st)
    (V_del failPending : Finset (Torus3D H.L)) :
    let st' := applySimultaneousCommit st P.σ η V_del failPending
    st'.stage = st.stage ∧ st'.t = st.t ∧ st'.t0 = st.t0 ∧ st'.E = st.E ∧
    (∀ i ∈ st'.terminalSet, (st'.site i).a = P.σ * Anderson3D.signVal (η i)) ∧
    (∀ i ∈ st'.activeSet, (st'.site i).kind = .coupled →
      (st'.site i).a ^ 2 + st'.t = Replay.lambdaSq P.σ P.q H.m) ∧
    (∀ i ∈ st'.activeSet, P.c_r ≤ (st'.site i).rExact.im ∧ (st'.site i).rExact.im ≤ P.C_r ∧
      ‖(st'.site i).rExact‖ ≤ P.C_r) ∧
    (∀ i ∈ st'.activeSet, P.c_A ≤ ‖st'.siteA i‖ ∧ ‖st'.siteA i‖ ≤ P.C_A ∧ ‖st'.siteA i - 1‖ ≤ 1 / 3) ∧
    (∀ i ∈ st'.activeSet, P.c_ell ≤ (st'.site i).ℓ ∧ (st'.site i).ℓ ≤ P.C_ell) ∧
    (∀ i ∈ st'.activeSet, |(st'.site i).a| ≤ P.M_aux) ∧
    (∀ i ∈ st'.activeSet, (st'.site i).kind = .coupled →
      let κ := ((st'.site i).a : ℂ) + ((st'.site i).rExact)⁻¹
      P.c_κ ≤ -κ.im ∧ -κ.im ≤ P.C_κ ∧ ‖κ‖ ≤ P.C_κ) := by
  intro st'
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [applySimultaneousCommit_terminalSet, Finset.mem_union] at hi
    by_cases hiV : i ∈ V_del
    · simp [st', applySimultaneousCommit, hiV]
    · have hiT : i ∈ st.terminalSet := hi.resolve_right hiV
      dsimp only [st', applySimultaneousCommit]; rw [ite_eq_right hiV]
      split_ifs <;> exact hleg.term_true i hiT
  · intro i hi hc
    have hs := applySimultaneousCommit_site_surv st P.σ η V_del failPending hi
    rw [hs.2.2.2.1]; exact hleg.coupled_cons i hs.1 (hs.2.2.1 ▸ hc)
  · intro i hi
    have hs := applySimultaneousCommit_site_surv st P.σ η V_del failPending hi
    rw [hs.2.2.2.2.2.1]; exact hleg.r_bounds i hs.1
  · intro i hi
    have hs := applySimultaneousCommit_site_surv st P.σ η V_del failPending hi
    rw [applySimultaneousCommit_siteA_surv st P.σ η V_del failPending hi]; exact hleg.A_bounds i hs.1
  · intro i hi
    have hs := applySimultaneousCommit_site_surv st P.σ η V_del failPending hi
    rw [hs.2.2.2.2.1]; exact hleg.ell_bounds i hs.1
  · intro i hi
    have hs := applySimultaneousCommit_site_surv st P.σ η V_del failPending hi
    rw [hs.2.2.2.1]; exact hleg.a_bound i hs.1
  · intro i hi hc
    have hs := applySimultaneousCommit_site_surv st P.σ η V_del failPending hi
    dsimp only; rw [hs.2.2.2.1, hs.2.2.2.2.2.1]
    exact hleg.kappa_bounds i hs.1 (hs.2.2.1 ▸ hc)

/-! ### 3B. Collapsed Metric `(B)` & Sphere-Packing Active Fraction `#active ≥ L³/2` -/

/-- **Sphere-Packing Volume Bound for Separated Groups on `Torus3D L`**:
If each group `grp g` (`g ∈ Groups`) is nonempty of size `≤ M`, and distinct groups are separated
by `torusL1Dist L u v > 6 * s` with `1 ≤ s` and `2 * s ≤ L`, then placing an `s³` cube at one
anchor of each group yields `Groups.card * s³ ≤ L³`, hence `(Groups.biUnion grp).card * s³ ≤ M * L³`! -/
theorem separated_groups_volume_packing {L : ℕ} [NeZero L] {ι : Type*} [DecidableEq ι]
    (Groups : Finset ι) (grp : ι → Finset (Torus3D L)) (M s : ℕ)
    (hs1 : 1 ≤ s) (hsL : 2 * s ≤ L)
    (hne : ∀ g ∈ Groups, (grp g).Nonempty)
    (hsize : ∀ g ∈ Groups, (grp g).card ≤ M)
    (hsep : ∀ g₁ ∈ Groups, ∀ g₂ ∈ Groups, g₁ ≠ g₂ →
      ∀ u ∈ grp g₁, ∀ v ∈ grp g₂, 6 * s < ResetGeom.torusL1Dist L u v) :
    Groups.card * s ^ 3 ≤ L ^ 3 ∧ (Groups.biUnion grp).card * s ^ 3 ≤ M * L ^ 3 := by
  choose anchor hanchor using fun (g : {x // x ∈ Groups}) => hne g.1 g.2
  let φ : {x // x ∈ Groups} × SweepCommit.Cube3D s → Torus3D L := fun p d =>
    anchor p.1 d + ((p.2 d).val : ZMod L)
  have hdist_u : ∀ (g : {x // x ∈ Groups}) (u : SweepCommit.Cube3D s),
      ResetGeom.torusL1Dist L (anchor g) (φ (g, u)) ≤ 3 * s := fun g u => by
    unfold ResetGeom.torusL1Dist; rw [Fin.sum_univ_three]
    have hcoord : ∀ d : Fin 3, ResetGeom.zmodDist (anchor g d) (φ (g, u) d) ≤ s := fun d => by
      dsimp only [φ]
      rw [ResetGeom.zmodDist_add_natCast (anchor g d) (by have := (u d).isLt; omega)]
      exact (u d).isLt.le
    have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2; omega
  have hinj : Function.Injective φ := by
    rintro ⟨g₁, u₁⟩ ⟨g₂, u₂⟩ heq
    have hg : g₁ = g₂ := by
      by_contra hne_g
      have hgt := hsep g₁.1 g₁.2 g₂.1 g₂.2 (fun h => hne_g (Subtype.ext h))
        (anchor g₁) (hanchor g₁) (anchor g₂) (hanchor g₂)
      have htri := ResetGeom.torusL1Dist_triangle L (anchor g₁) (φ (g₁, u₁)) (anchor g₂)
      have hd1 := hdist_u g₁ u₁; have hd2 := hdist_u g₂ u₂
      rw [heq] at htri hd1; rw [ResetGeom.torusL1Dist_comm L (φ (g₂, u₂)) (anchor g₂)] at htri
      omega
    subst hg
    refine Prod.ext rfl (funext fun d => Fin.ext ?_)
    have hcd := congrFun heq d; dsimp only [φ] at hcd
    have hcast : ((u₁ d).val : ZMod L) = ((u₂ d).val : ZMod L) := add_left_cancel hcd
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (by have := (u₁ d).isLt; omega),
      ZMod.val_natCast_of_lt (by have := (u₂ d).isLt; omega)] at hv
    exact hv
  have hcard_le : Fintype.card ({x // x ∈ Groups} × SweepCommit.Cube3D s) ≤ Fintype.card (Torus3D L) :=
    Fintype.card_le_of_injective φ hinj
  rw [TraceBridge.card_torus3D] at hcard_le
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ] at hcard_le
  have hbi : (Groups.biUnion grp).card ≤ Groups.card * M :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun g hg => hsize g hg).trans (by simp))
  refine ⟨hcard_le, ?_⟩
  calc (Groups.biUnion grp).card * s ^ 3
      ≤ (Groups.card * M) * s ^ 3 := Nat.mul_le_mul_right _ hbi
    _ = M * (Groups.card * s ^ 3) := by ring
    _ ≤ M * L ^ 3 := Nat.mul_le_mul_left M hcard_le

/-- **Simultaneous Clearing Collapsed Metric `(B)` & Active Fraction Step**:
Directly wires `SweepCommit.clearing_boxes_disjoint`, `ResetGeom.torus_collapsed_metric_group_step`,
and `separated_groups_volume_packing` for any set `Succ` of successful cleared groups obeying
`StageState.HeatClearingSuccessBounds`! -/
theorem commit_collapsed_metric_and_active_frac (P : ScaleParams) (H : HorizonConfig P)
    (η : Torus3D H.L → Bool) (st : GlobalStageState H.L)
    {ι : Type*} [DecidableEq ι] (Succ : Finset ι)
    (inp : ι → HeatBoxInput H.L) (T_ext : ι → Finset (Torus3D H.L))
    (ΔG DG : ι → Matrix (Torus3D H.L) (Torus3D H.L) ℂ) (C_out : ℝ)
    (ht_eq : ∀ c ∈ Succ, (inp c).t = st.t) (ht1 : st.t ≤ 1) (ht0 : 0 < st.t)
    (hsucc : ∀ c ∈ Succ, HeatClearingSuccessBounds H.L (inp c) (T_ext c) (ΔG c) (DG c) C_out)
    (R_conn R_ext : ℕ) (hR_ext : st.t ^ (-4 : ℝ) ≤ (R_ext : ℝ))
    (hcore_sep : ∀ c₁ ∈ Succ, ∀ c₂ ∈ Succ, c₁ ≠ c₂ →
      ∀ x ∈ (inp c₁).B, ∀ y ∈ (inp c₂).B, R_conn < ResetGeom.torusL1Dist H.L x y)
    (hmargin : 2 * R_ext ≤ R_conn)
    {a_in b_in : ℝ} (ha0 : 0 ≤ a_in) (ha1 : a_in ≤ 1) (hb0 : 0 ≤ b_in)
    (hold : ∀ x y : Torus3D H.L,
      a_in * (ResetGeom.torusL1Dist H.L x y : ℝ) - b_in ≤ ResetGeom.collapsedDist H.L st.terminalSet x y)
    (M_grp s_pack : ℕ)
    (hM_ge : 2 * st.t ^ (-(1 + Freedman.ehPar)) ≤ (M_grp : ℝ))
    (hgap : 2 * (M_grp : ℝ) < a_in * ((R_conn - 2 * R_ext : ℕ) : ℝ) - b_in)
    (hslope_ok : (1 / 2 : ℝ) ≤ a_in - 2 * (M_grp : ℝ) / (a_in * ((R_conn - 2 * R_ext : ℕ) : ℝ) - b_in))
    (hadd_ok : b_in + 2 * (M_grp : ℝ) ≤ P.C_met * st.t ^ (-(103 / 100 : ℝ)))
    (hs1 : 1 ≤ s_pack) (hsL : 2 * s_pack ≤ H.L) (hs_sep : 6 * s_pack ≤ R_conn - 2 * R_ext)
    (hfrac_margin : H.L ^ 3 * s_pack ^ 3 + 2 * M_grp * H.L ^ 3 ≤ 2 * st.activeSet.card * s_pack ^ 3)
    (failPending : Finset (Torus3D H.L)) :
    let grp : ι → Finset (Torus3D H.L) := fun c => (inp c).B ∪ T_ext c
    let V_del : Finset (Torus3D H.L) := Succ.biUnion grp
    let st_comm := applySimultaneousCommit st P.σ η V_del failPending
    (∀ c₁ ∈ Succ, ∀ c₂ ∈ Succ, c₁ ≠ c₂ →
      ∀ u ∈ grp c₁, ∀ v ∈ grp c₂, R_conn - 2 * R_ext < ResetGeom.torusL1Dist H.L u v) ∧
    (∀ x y : Torus3D H.L,
      (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 - P.C_met * st_comm.t ^ (-(103 / 100 : ℝ)) ≤
        ResetGeom.collapsedDist H.L st_comm.terminalSet x y) ∧
    H.L ^ 3 ≤ 2 * st_comm.activeSet.card := by
  intro grp V_del st_comm
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  have hpad : ∀ c : {x // x ∈ Succ}, ∀ u ∈ grp c.1, ∃ x ∈ (inp c.1).B, ResetGeom.torusL1Dist H.L u x ≤ R_ext := by
    intro c u hu
    rcases Finset.mem_union.mp hu with huB | huT
    · exact ⟨u, huB, by rw [ResetGeom.torusL1Dist_self]; omega⟩
    · rcases (hsucc c.1 c.2).ext_loc u huT with ⟨b, hb, hdist⟩
      rw [ht_eq c.1 c.2] at hdist
      exact ⟨b, hb, by exact_mod_cast hdist.trans hR_ext⟩
  have hdisj := SweepCommit.clearing_boxes_disjoint
    (dist := ResetGeom.torusL1Dist H.L) (ResetGeom.torusL1Dist_comm H.L)
    (ResetGeom.torusL1Dist_triangle H.L) (ResetGeom.torusL1Dist_self H.L)
    (cores := fun c : {x // x ∈ Succ} => (inp c.1).B) (boxes := fun c : {x // x ∈ Succ} => grp c.1)
    R_conn R_ext
    (fun a b hab => hcore_sep a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h)))
    hpad hmargin
  have hsep_grp : ∀ c₁ ∈ Succ, ∀ c₂ ∈ Succ, c₁ ≠ c₂ →
      ∀ u ∈ grp c₁, ∀ v ∈ grp c₂, R_conn - 2 * R_ext < ResetGeom.torusL1Dist H.L u v :=
    fun c₁ h1 c₂ h2 hne => hdisj.1 ⟨c₁, h1⟩ ⟨c₂, h2⟩ (fun h => hne (congrArg Subtype.val h))
  have hsize : ∀ c ∈ Succ, (grp c).card ≤ M_grp := fun c hc => by
    have hb := (inp c).hB_card
    have he := (hsucc c hc).ext_count
    rw [ht_eq c hc] at hb he
    have hnu : st.t ^ (-Freedman.nuPar) ≤ st.t ^ (-(1 + Freedman.ehPar)) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by unfold Freedman.nuPar Freedman.ehPar; norm_num)
    have hcard_r : ((grp c).card : ℝ) ≤ (M_grp : ℝ) := by
      have hu : ((grp c).card : ℝ) ≤ ((inp c).B.card : ℝ) + ((T_ext c).card : ℝ) := by
        exact_mod_cast Finset.card_union_le (inp c).B (T_ext c)
      linarith
    exact_mod_cast hcard_r
  have hmet : ∀ x y : Torus3D H.L,
      (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 - P.C_met * st_comm.t ^ (-(103 / 100 : ℝ)) ≤
        ResetGeom.collapsedDist H.L st_comm.terminalSet x y := by
    intro x y
    have hstep := ResetGeom.torus_collapsed_metric_group_step hL3 st.terminalSet Succ grp
      ha0 ha1 hb0 hgap hsize
      (fun g₁ h1 g₂ h2 hne u hu v hv => by exact_mod_cast (hsep_grp g₁ h1 g₂ h2 hne u hu v hv).le)
      hold x y
    rw [applySimultaneousCommit_terminalSet]
    have h1 := mul_le_mul_of_nonneg_right hslope_ok (Nat.cast_nonneg (α := ℝ) (ResetGeom.torusL1Dist H.L x y))
    change _ ≤ ResetGeom.collapsedDist H.L (st.terminalSet ∪ V_del) x y
    have ht_same : st_comm.t = st.t := rfl
    rw [ht_same]; linarith
  have hpack := (separated_groups_volume_packing Succ grp M_grp s_pack hs1 hsL
    (fun c hc => ((inp c).hB_ne).mono Finset.subset_union_left) hsize
    (fun c₁ h1 c₂ h2 hne u hu v hv => lt_of_le_of_lt hs_sep (hsep_grp c₁ h1 c₂ h2 hne u hu v hv))).2
  have hact : H.L ^ 3 ≤ 2 * st_comm.activeSet.card := by
    rw [applySimultaneousCommit_activeSet]
    have hsdiff : st.activeSet.card ≤ (st.activeSet \ V_del).card + V_del.card := by
      have hsub := Finset.card_sdiff_add_card_inter st.activeSet V_del
      have hinter : (st.activeSet ∩ V_del).card ≤ V_del.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hs3_pos : 0 < s_pack ^ 3 := pow_pos (by omega) 3
    have hmul : H.L ^ 3 * s_pack ^ 3 ≤ (2 * (st.activeSet \ V_del).card) * s_pack ^ 3 := by
      have h1 : 2 * V_del.card * s_pack ^ 3 ≤ 2 * M_grp * H.L ^ 3 := by
        calc 2 * V_del.card * s_pack ^ 3 = 2 * (V_del.card * s_pack ^ 3) := by ring
          _ ≤ 2 * (M_grp * H.L ^ 3) := Nat.mul_le_mul_left 2 hpack
          _ = 2 * M_grp * H.L ^ 3 := by ring
      have h2 : 2 * st.activeSet.card * s_pack ^ 3 ≤
          2 * (st.activeSet \ V_del).card * s_pack ^ 3 + 2 * V_del.card * s_pack ^ 3 := by
        have := Nat.mul_le_mul_right (s_pack ^ 3) (Nat.mul_le_mul_left 2 hsdiff)
        linarith
      omega
    exact Nat.le_of_mul_le_mul_right hmul hs3_pos
  exact ⟨hsep_grp, hmet, hact⟩

/-! ### 3C. Combined Local `HeatClearingSuccessBounds`, Multi-Block Cross-Talk,
Complex Square, Fourth Cap & Weighted Defect -/

/-- **Combined Exterior + Core-Completion Local Survivor Bounds**:
Combines `ΔG` (exterior heating) and `DG` (core completion) from `StageState.HeatClearingSuccessBounds`
into unified `O(t^{s/2})` row `ℓ²`, `O(t^{s/2} H^{1/4})` row `ℓ⁴`, `O(t^{-1 - δ/2})` HS²,
near-range spatial, and `a + b` diagonal-split bounds on `R_loc = A₀ \ (B ∪ T_ext)`. -/
theorem heatSuccess_combined_local_bounds {L : ℕ} [NeZero L]
    (inp : HeatBoxInput L) (T_ext : Finset (Torus3D L)) (ΔG DG : Matrix (Torus3D L) (Torus3D L) ℂ) {C_out : ℝ}
    (ht1 : inp.t ≤ 1) (hCout : 0 ≤ C_out) (hb : HeatClearingSuccessBounds L inp T_ext ΔG DG C_out) :
    let R_loc := inp.A0 \ (inp.B ∪ T_ext); let δG : Matrix (Torus3D L) (Torus3D L) ℂ := ΔG + DG
    let C_l2 : ℝ := C_out + Real.sqrt C_out; let C_l4 : ℝ := C_out + C_out ^ (1 / 4 : ℝ)
    (∀ i ∈ R_loc, Real.sqrt (inp.t * ∑ j ∈ R_loc, ‖δG i j‖ ^ 2) ≤ C_l2 * inp.t ^ (Freedman.sPar / 2)) ∧
    (∀ i ∈ R_loc, (inp.t ^ 2 * ∑ j ∈ R_loc, ‖δG i j‖ ^ 4) ^ (1 / 4 : ℝ) ≤ C_l4 * inp.t ^ (Freedman.sPar / 2) * inp.t ^ ((1 + Freedman.deltaPar) / 4)) ∧
    (inp.t * ∑ i ∈ R_loc, ∑ j ∈ R_loc, ‖δG i j‖ ^ 2 ≤ 4 * C_out * inp.t ^ (-(1 + (1 / 2 : ℝ) * Freedman.deltaPar))) ∧
    (∀ i ∈ R_loc, ∀ j ∈ R_loc, (ResetGeom.torusL1Dist L i j : ℝ) ≤ inp.t ^ (-3 : ℝ) →
      (1 + (ResetGeom.torusL1Dist L i j : ℝ)) ^ Freedman.betaPar * ‖δG i j‖ ≤ 3 * C_out * inp.t ^ (Freedman.sPar / 2)) ∧
    (∃ a b : Torus3D L → ℂ, (∀ i ∈ R_loc, δG i i = a i + b i) ∧
      (∑ i ∈ R_loc, ‖a i‖ ^ 2 ≤ 4 * C_out * inp.t ^ (-(1 : ℝ) + Freedman.ePar - Freedman.nuPar)) ∧
      (∀ i ∈ R_loc, ‖b i‖ ≤ C_out * inp.t ^ ((31 / 100 : ℝ) * Freedman.deltaPar))) := by
  intro R_loc δG C_l2 C_l4; have ht0 := inp.ht_pos; have hR_sub : R_loc ⊆ inp.A0 := Finset.sdiff_subset
  have hmarg := SweepCommit.commit_exponent_margins
  have hpow_le : ∀ {α β : ℝ}, β ≤ α → inp.t ^ α ≤ inp.t ^ β := fun h => Real.rpow_le_rpow_of_exponent_ge ht0 ht1 h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    let u : {j // j ∈ R_loc} → ℂ := fun j => (Real.sqrt inp.t : ℂ) * ΔG i j.1
    let v : {j // j ∈ R_loc} → ℂ := fun j => (Real.sqrt inp.t : ℂ) * DG i j.1
    have htri := Traces.vecNorm_add_le u v
    have hsum_eq : Traces.vecNorm (u + v) = Real.sqrt (inp.t * ∑ j ∈ R_loc, ‖δG i j‖ ^ 2) := by
      unfold Traces.vecNorm Traces.vecNormSq; congr 1; rw [Finset.mul_sum, ← Finset.sum_coe_sort R_loc]
      exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply, u, v, ← mul_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht0.le]; rfl
    have hu_le : Traces.vecNorm u ≤ C_out * inp.t ^ (Freedman.sPar / 2) := by
      have h1 : Traces.vecNormSq u ≤ inp.t * ∑ j ∈ inp.A0, ‖ΔG i j‖ ^ 2 := by
        unfold Traces.vecNormSq; rw [Finset.mul_sum]
        calc ∑ j : {x // x ∈ R_loc}, ‖u j‖ ^ 2 = ∑ j ∈ R_loc, inp.t * ‖ΔG i j‖ ^ 2 := by rw [← Finset.sum_coe_sort R_loc]; exact Finset.sum_congr rfl fun j _ => by simp [u, mul_pow, Real.sq_sqrt ht0.le]
          _ ≤ ∑ j ∈ inp.A0, inp.t * ‖ΔG i j‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg hR_sub fun _ _ _ => mul_nonneg ht0.le (sq_nonneg _)
      exact (Real.sqrt_le_sqrt h1).trans (hb.ext_row_l2 i (hR_sub hi))
    have hv_le : Traces.vecNorm v ≤ Real.sqrt C_out * inp.t ^ (Freedman.sPar / 2) := by
      have hv_sq : Traces.vecNormSq v = inp.t * ∑ j ∈ R_loc, ‖DG i j‖ ^ 2 := by
        unfold Traces.vecNormSq; rw [Finset.mul_sum, ← Finset.sum_coe_sort R_loc]; exact Finset.sum_congr rfl fun j _ => by simp [v, mul_pow, Real.sq_sqrt ht0.le]
      have hsq : Real.sqrt (C_out * inp.t ^ Freedman.ePar) ≤ Real.sqrt C_out * inp.t ^ (Freedman.sPar / 2) := by
        rw [Real.sqrt_mul hCout, Real.sqrt_eq_rpow (inp.t ^ Freedman.ePar), ← Real.rpow_mul ht0.le]
        exact mul_le_mul_of_nonneg_left (hpow_le (by linarith [hmarg.2.2.2.2.2.1])) (Real.sqrt_nonneg _)
      exact (Real.sqrt_le_sqrt (hv_sq.le.trans (hb.core_row_l2_sq i hi))).trans hsq
    rw [← hsum_eq]; dsimp only [C_l2]; linarith
  · intro i hi
    let u : {j // j ∈ R_loc} → ℂ := fun j => (Real.sqrt inp.t : ℂ) * ΔG i j.1
    let v : {j // j ∈ R_loc} → ℂ := fun j => (Real.sqrt inp.t : ℂ) * DG i j.1
    have hmink := SweepCommit.l4_norm_add_le u v
    have hpow4_eq : ∀ (M : Matrix (Torus3D L) (Torus3D L) ℂ), (∑ j : {x // x ∈ R_loc}, ‖(Real.sqrt inp.t : ℂ) * M i j.1‖ ^ 4) = inp.t ^ 2 * ∑ j ∈ R_loc, ‖M i j‖ ^ 4 := fun M => by
      rw [Finset.mul_sum, ← Finset.sum_coe_sort R_loc]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, show (Real.sqrt inp.t) ^ 4 = ((Real.sqrt inp.t) ^ 2) ^ 2 by ring, Real.sq_sqrt ht0.le]
    have hlhs_eq : (∑ j : {x // x ∈ R_loc}, ‖u j + v j‖ ^ 4) = inp.t ^ 2 * ∑ j ∈ R_loc, ‖δG i j‖ ^ 4 := by
      have : ∀ j : {x // x ∈ R_loc}, u j + v j = (Real.sqrt inp.t : ℂ) * δG i j.1 := fun j => by dsimp only [u, v, δG]; rw [Matrix.add_apply, mul_add]
      simp_rw [this]; exact hpow4_eq δG
    have hu_le : (∑ j : {x // x ∈ R_loc}, ‖u j‖ ^ 4) ^ (1 / 4 : ℝ) ≤ C_out * inp.t ^ (Freedman.sPar / 2) * inp.t ^ ((1 + Freedman.deltaPar) / 4) := by
      rw [hpow4_eq ΔG]
      have hsub : inp.t ^ 2 * ∑ j ∈ R_loc, ‖ΔG i j‖ ^ 4 ≤ inp.t ^ 2 * ∑ j ∈ inp.A0, ‖ΔG i j‖ ^ 4 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hR_sub fun _ _ _ => pow_nonneg (norm_nonneg _) 4) (sq_nonneg _)
      have hss : ∀ x : ℝ, 0 ≤ x → x ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt x) := fun x hx => by rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; norm_num
      rw [hss _ (by positivity)]; exact (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hsub)).trans (hb.ext_row_l4 i (hR_sub hi))
    have hv_le : (∑ j : {x // x ∈ R_loc}, ‖v j‖ ^ 4) ^ (1 / 4 : ℝ) ≤ C_out ^ (1 / 4 : ℝ) * inp.t ^ (Freedman.sPar / 2) * inp.t ^ ((1 + Freedman.deltaPar) / 4) := by
      rw [hpow4_eq DG]; have h1 := Real.rpow_le_rpow (by positivity) (hb.core_row_l4 i hi) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [Real.mul_rpow hCout (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le] at h1
      have hexp : inp.t ^ ((1 + 3 * Freedman.ePar) * (1 / 4 : ℝ)) ≤ inp.t ^ (Freedman.sPar / 2) * inp.t ^ ((1 + Freedman.deltaPar) / 4) := by
        rw [← Real.rpow_add ht0]; exact hpow_le (by unfold Freedman.sPar Freedman.deltaPar Freedman.ePar; norm_num)
      exact h1.trans ((mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hCout _)).trans_eq (by ring))
    rw [← hlhs_eq]; dsimp only [C_l4]; linarith
  · have hpt : ∀ i ∈ R_loc, ∀ j ∈ R_loc, ‖δG i j‖ ^ 2 ≤ 2 * ‖ΔG i j‖ ^ 2 + 2 * ‖DG i j‖ ^ 2 := fun i _ j _ => by
      change ‖ΔG i j + DG i j‖ ^ 2 ≤ 2 * ‖ΔG i j‖ ^ 2 + 2 * ‖DG i j‖ ^ 2
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (ΔG i j) (DG i j)) 2, sq_nonneg (‖ΔG i j‖ - ‖DG i j‖)]
    have h1 : inp.t * ∑ i ∈ R_loc, ∑ j ∈ R_loc, ‖ΔG i j‖ ^ 2 ≤ C_out * inp.t ^ (-(1 + (1 / 2 : ℝ) * Freedman.deltaPar)) :=
      (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg hR_sub fun _ _ _ => sq_nonneg _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hR_sub fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) ht0.le).trans hb.ext_hs_sq
    have h2 : inp.t * ∑ i ∈ R_loc, ∑ j ∈ R_loc, ‖DG i j‖ ^ 2 ≤ C_out * inp.t ^ (-(1 + (1 / 2 : ℝ) * Freedman.deltaPar)) := by
      refine hb.core_hs_sq.trans ?_; rw [mul_div_assoc]; refine mul_le_mul_of_nonneg_left ?_ hCout
      calc (inp.B.card : ℝ) / inp.t ≤ inp.t ^ (-Freedman.nuPar) / inp.t ^ (1 : ℝ) := by rw [Real.rpow_one]; exact div_le_div_of_nonneg_right inp.hB_card ht0.le
        _ = inp.t ^ (-Freedman.nuPar - 1) := (Real.rpow_sub ht0 _ _).symm
        _ ≤ inp.t ^ (-(1 + (1 / 2 : ℝ) * Freedman.deltaPar)) := hpow_le (by unfold Freedman.nuPar Freedman.deltaPar; norm_num)
    have hsum : ∑ i ∈ R_loc, ∑ j ∈ R_loc, ‖δG i j‖ ^ 2 ≤ 2 * (∑ i ∈ R_loc, ∑ j ∈ R_loc, ‖ΔG i j‖ ^ 2) + 2 * (∑ i ∈ R_loc, ∑ j ∈ R_loc, ‖DG i j‖ ^ 2) :=
      (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt i hi j hj).trans_eq (by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum])
    linarith [mul_le_mul_of_nonneg_left hsum ht0.le]
  · intro i hi j hj hdist
    have h1d_nn : 0 ≤ 1 + (ResetGeom.torusL1Dist L i j : ℝ) := by positivity
    have h1d_le : (1 + (ResetGeom.torusL1Dist L i j : ℝ)) ^ Freedman.betaPar ≤ 2 * inp.t ^ (-3 * Freedman.betaPar) := by
      have h1le : (1 : ℝ) ≤ inp.t ^ (-3 : ℝ) := by rw [Real.rpow_neg ht0.le]; exact (one_le_inv₀ (Real.rpow_pos_of_pos ht0 _)).2 (Real.rpow_le_one ht0.le ht1 (by norm_num))
      have hβ0 : 0 < Freedman.betaPar := by unfold Freedman.betaPar; norm_num
      have hβ1 : Freedman.betaPar ≤ 1 := by unfold Freedman.betaPar; norm_num
      calc (1 + (ResetGeom.torusL1Dist L i j : ℝ)) ^ Freedman.betaPar ≤ (2 * inp.t ^ (-3 : ℝ)) ^ Freedman.betaPar := Real.rpow_le_rpow h1d_nn (by linarith) hβ0.le
        _ = 2 ^ Freedman.betaPar * (inp.t ^ (-3 : ℝ)) ^ Freedman.betaPar := Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht0.le _)
        _ ≤ 2 * (inp.t ^ (-3 : ℝ)) ^ Freedman.betaPar := mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ1).trans_eq (Real.rpow_one 2)) (Real.rpow_nonneg (Real.rpow_nonneg ht0.le _) _)
        _ = 2 * inp.t ^ (-3 * Freedman.betaPar) := by rw [← Real.rpow_mul ht0.le]
    have hcore_sp : (1 + (ResetGeom.torusL1Dist L i j : ℝ)) ^ Freedman.betaPar * ‖DG i j‖ ≤ 2 * C_out * inp.t ^ (Freedman.sPar / 2) := by
      calc (1 + (ResetGeom.torusL1Dist L i j : ℝ)) ^ Freedman.betaPar * ‖DG i j‖ ≤ (2 * inp.t ^ (-3 * Freedman.betaPar)) * (C_out * inp.t ^ Freedman.ePar) := mul_le_mul h1d_le (hb.core_max i hi j hj) (norm_nonneg _) (by positivity)
        _ = 2 * C_out * inp.t ^ (Freedman.ePar - 3 * Freedman.betaPar) := by rw [show (2 * inp.t ^ (-3 * Freedman.betaPar)) * (C_out * inp.t ^ Freedman.ePar) = 2 * C_out * (inp.t ^ (-3 * Freedman.betaPar) * inp.t ^ Freedman.ePar) by ring, ← Real.rpow_add ht0]; congr 2; ring
        _ ≤ 2 * C_out * inp.t ^ (Freedman.sPar / 2) := mul_le_mul_of_nonneg_left (hpow_le hmarg.2.2.2.2.2.2.1.le) (by positivity)
    have htri := mul_le_mul_of_nonneg_left (norm_add_le (ΔG i j) (DG i j)) (Real.rpow_nonneg h1d_nn Freedman.betaPar)
    rw [mul_add] at htri; change (1 + (ResetGeom.torusL1Dist L i j : ℝ)) ^ Freedman.betaPar * ‖ΔG i j + DG i j‖ ≤ _
    linarith [hb.ext_spatial i (hR_sub hi) j (hR_sub hj)]
  · rcases hb.ext_diag_split with ⟨a₀, b, hsp, ha₀, hb₀⟩
    refine ⟨fun i => a₀ i + DG i i, b, fun i hi => by dsimp only [δG]; rw [Matrix.add_apply, hsp i (hR_sub hi)]; ring, ?_, fun i hi => hb₀ i (hR_sub hi)⟩
    have h1 : ∑ i ∈ R_loc, ‖a₀ i‖ ^ 2 ≤ C_out * inp.t ^ (-(1 : ℝ) + Freedman.ePar - Freedman.nuPar) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hR_sub fun _ _ _ => sq_nonneg _).trans <|
        ha₀.trans (mul_le_mul_of_nonneg_left (hpow_le (by unfold Freedman.deltaPar Freedman.ePar Freedman.nuPar; norm_num)) hCout)
    have h2 : ∑ i ∈ R_loc, ‖DG i i‖ ^ 2 ≤ C_out * inp.t ^ (-(1 : ℝ) + Freedman.ePar - Freedman.nuPar) := hb.core_diag_l2_sq.trans <| by
      calc C_out * (inp.B.card : ℝ) * inp.t ^ (Freedman.ePar - 1) ≤ C_out * inp.t ^ (-Freedman.nuPar) * inp.t ^ (Freedman.ePar - 1) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left inp.hB_card hCout) (Real.rpow_nonneg ht0.le _)
        _ = C_out * inp.t ^ (-(1 : ℝ) + Freedman.ePar - Freedman.nuPar) := by rw [mul_assoc, ← Real.rpow_add ht0]; congr 2; ring
    have hpt : ∀ i ∈ R_loc, ‖a₀ i + DG i i‖ ^ 2 ≤ 2 * ‖a₀ i‖ ^ 2 + 2 * ‖DG i i‖ ^ 2 := fun i _ => by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a₀ i) (DG i i)) 2, sq_nonneg (‖a₀ i‖ - ‖DG i i‖)]
    calc ∑ i ∈ R_loc, ‖a₀ i + DG i i‖ ^ 2 ≤ ∑ i ∈ R_loc, (2 * ‖a₀ i‖ ^ 2 + 2 * ‖DG i i‖ ^ 2) := Finset.sum_le_sum hpt
      _ = 2 * (∑ i ∈ R_loc, ‖a₀ i‖ ^ 2) + 2 * (∑ i ∈ R_loc, ‖DG i i‖ ^ 2) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 4 * C_out * inp.t ^ (-(1 : ℝ) + Freedman.ePar - Freedman.nuPar) := by linarith

/-- **Multi-Block Cross-Talk Row & Pair Aggregation**:
Directly invokes `SweepCommit.simultaneous_multiblock_crosstalk_bound` on every surviving site `i`
where at most one committed group `c₀ ∈ Succ` is within `3 t^{-4}` and all other groups contribute
summable exponential cross-talk `≤ ε_tail`. -/
theorem commit_multiblock_crosstalk_aggregate {ι : Type*} [DecidableEq ι]
    (Succ : Finset ι) (contrib : ι → ℝ) {M_near ε_tail total : ℝ}
    (hM : 0 ≤ M_near) (htot : total ≤ ∑ c ∈ Succ, contrib c)
    (hnear_or_remote :
      (∃ c₀ ∈ Succ, contrib c₀ ≤ M_near ∧ ∑ c ∈ Succ.erase c₀, contrib c ≤ ε_tail) ∨
      (∑ c ∈ Succ, contrib c ≤ ε_tail)) :
    total ≤ M_near + ε_tail :=
  htot.trans (SweepCommit.simultaneous_multiblock_crosstalk_bound Succ contrib hM hnear_or_remote)

/-- **Post-Commit Complex-Square Shifted Cap**:
Wires `SweepCommit.commit_complex_square_opNorm_bound` + `SweepCommit.pullback_diag_congr_opNorm` +
`SweepCommit.opNormLe_submat` to bound `‖(I + K_comm)/2‖_op ≤ ρ_pre1 + Δ_K / 2`. -/
theorem commit_survivor_shifted_cap (P : ScaleParams) (H : HorizonConfig P)
    (η : Torus3D H.L → Bool) (st_pre : GlobalStageState H.L)
    (hleg : LegalStageBoundary P H η st_pre)
    (V_del failPending : Finset (Torus3D H.L))
    (hcomm_invL : (applySimultaneousCommit st_pre P.σ η V_del failPending).fullRes *
      (applySimultaneousCommit st_pre P.σ η V_del failPending).fullOp = 1)
    {B_h ε₂ ε_diag ρ_pre1 : ℝ}
    (hBh : 0 ≤ B_h) (hε₂ : 0 ≤ ε₂) (hεd : 0 ≤ ε_diag)
    (hB_pre : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + st_pre.activeK)) ρ_pre1)
    (hin_l2 : ∀ i ∈ (applySimultaneousCommit st_pre P.σ η V_del failPending).activeSet,
      Real.sqrt (st_pre.t * ∑ j ∈ (applySimultaneousCommit st_pre P.σ η V_del failPending).activeSet,
        ‖st_pre.fullRes i j‖ ^ 2) ≤ B_h)
    (hdh_l2 : ∀ i ∈ (applySimultaneousCommit st_pre P.σ η V_del failPending).activeSet,
      Real.sqrt (st_pre.t * ∑ j ∈ (applySimultaneousCommit st_pre P.σ η V_del failPending).activeSet,
        ‖(applySimultaneousCommit st_pre P.σ η V_del failPending).fullRes i j - st_pre.fullRes i j‖ ^ 2) ≤ ε₂)
    (hWdiag_diff : ∀ i : {x // x ∈ (applySimultaneousCommit st_pre P.σ η V_del failPending).activeSet},
      let st_comm := applySimultaneousCommit st_pre P.σ η V_del failPending
      ‖(st_comm.siteWdiag i.1) ^ 2 - (st_pre.siteWdiag i.1) ^ 2‖ ≤ ε_diag) :
    let st_comm := applySimultaneousCommit st_pre P.σ η V_del failPending
    Traces.OpNormLe (((1 : ℂ) / 2) • (1 + st_comm.activeK))
      (ρ_pre1 + (P.C_A ^ 2 * (ε₂ * (2 * B_h + ε₂)) +
        (st_pre.t * ε_diag + P.C_A ^ 2 * (ε₂ * (2 * B_h + ε₂)))) / 2) := by
  intro st_comm
  have hL3 : 3 ≤ H.L := by have := H.hL_ge8; omega
  have ht0 : 0 < st_pre.t := hleg.t_eq ▸ H.clock_pos st_pre.stage
  have hCA_nn : 0 ≤ P.C_A := le_trans P.hcA_pos.le P.hcA_le
  have hsurv_sub : st_comm.activeSet ⊆ st_pre.activeSet := by
    rw [applySimultaneousCommit_activeSet]; exact Finset.sdiff_subset
  have hsym_pre : st_pre.fullResᵀ = st_pre.fullRes := fullRes_transpose hL3 st_pre hleg.inv_left
  have hsym_comm : st_comm.fullResᵀ = st_comm.fullRes := fullRes_transpose hL3 st_comm hcomm_invL
  let R_sub : Finset {x // x ∈ st_pre.activeSet} := Finset.univ.filter (fun i => i.1 ∈ st_comm.activeSet)
  let eR : {x // x ∈ st_comm.activeSet} ≃ {i : {x // x ∈ st_pre.activeSet} // i ∈ R_sub} :=
    { toFun := fun i => ⟨⟨i.1, hsurv_sub i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
      invFun := fun i => ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let K_pre_R : Matrix {x // x ∈ st_comm.activeSet} {x // x ∈ st_comm.activeSet} ℂ :=
    fun i j => st_pre.activeK ⟨i.1, hsurv_sub i.2⟩ ⟨j.1, hsurv_sub j.2⟩
  have hB_sub : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + K_pre_R)) ρ_pre1 := by
    have hsub := SweepCommit.opNormLe_submat hB_pre R_sub
    refine ⟨hsub.1, fun v => ?_⟩
    let v' : {i : {x // x ∈ st_pre.activeSet} // i ∈ R_sub} → ℂ := fun i => v (eR.symm i)
    have hv_eq : Traces.vecNorm v' = Traces.vecNorm v := by
      unfold Traces.vecNorm Traces.vecNormSq; congr 1
      exact (Fintype.sum_equiv eR _ _ fun i => by simp [v']).symm
    have hmul_eq : Traces.vecNorm ((((1 : ℂ) / 2) • (1 + K_pre_R)) *ᵥ v) =
        Traces.vecNorm (Traces.submat (((1 : ℂ) / 2) • (1 + st_pre.activeK)) R_sub R_sub *ᵥ v') := by
      unfold Traces.vecNorm Traces.vecNormSq; congr 1
      refine Fintype.sum_equiv eR _ _ fun i => ?_
      congr 2; simp only [Matrix.mulVec, dotProduct, Traces.submat, Matrix.smul_apply,
        Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
      refine Fintype.sum_equiv eR _ _ fun j => ?_
      simp only [K_pre_R, v', Equiv.symm_apply_apply]
      have hij_iff : i = j ↔ (eR i).1 = (eR j).1 :=
        ⟨fun h => by rw [h], fun h => Subtype.ext (congrArg (fun a : {x // x ∈ st_pre.activeSet} => a.1) h)⟩
      by_cases hij : i = j
      · rw [ite_eq_left hij, ite_eq_left (hij_iff.mp hij)]; rfl
      · rw [ite_eq_right hij, ite_eq_right (fun h => hij (hij_iff.mpr h))]; rfl
    rw [hmul_eq, ← hv_eq]; exact hsub.2 v'
  let h_in : Matrix {x // x ∈ st_comm.activeSet} {x // x ∈ st_comm.activeSet} ℂ :=
    fun i j => (Real.sqrt st_pre.t : ℂ) * st_pre.fullRes i.1 j.1
  let h_out : Matrix {x // x ∈ st_comm.activeSet} {x // x ∈ st_comm.activeSet} ℂ :=
    fun i j => (Real.sqrt st_pre.t : ℂ) * st_comm.fullRes i.1 j.1
  have hcsq := SweepCommit.commit_complex_square_opNorm_bound h_in h_out hBh hε₂
    (fun i j => by dsimp only [h_in]; rw [show st_pre.fullRes i.1 j.1 = st_pre.fullRes j.1 i.1 from congrFun (congrFun hsym_pre j.1) i.1])
    (fun i j => by dsimp only [h_out]; rw [show st_comm.fullRes i.1 j.1 = st_comm.fullRes j.1 i.1 from congrFun (congrFun hsym_comm j.1) i.1])
    (fun i => by
      have heq : ∑ j : {x // x ∈ st_comm.activeSet}, ‖h_in i j‖ ^ 2 =
          st_pre.t * ∑ j ∈ st_comm.activeSet, ‖st_pre.fullRes i.1 j‖ ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_coe_sort st_comm.activeSet]
        exact Finset.sum_congr rfl fun j _ => by simp [h_in, mul_pow, Real.sq_sqrt ht0.le]
      rw [heq]; exact hin_l2 i.1 i.2)
    (fun i => by
      have heq : ∑ j : {x // x ∈ st_comm.activeSet}, ‖h_out i j - h_in i j‖ ^ 2 =
          st_pre.t * ∑ j ∈ st_comm.activeSet, ‖st_comm.fullRes i.1 j - st_pre.fullRes i.1 j‖ ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_coe_sort st_comm.activeSet]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [h_out, h_in, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht0.le]
      rw [heq]; exact hdh_l2 i.1 i.2)
  let dA : {x // x ∈ st_comm.activeSet} → ℂ := fun i => st_pre.siteA i.1
  let diffSq : Matrix {x // x ∈ st_comm.activeSet} {x // x ∈ st_comm.activeSet} ℂ :=
    Matrix.of fun i j => h_out i j ^ 2 - h_in i j ^ 2
  let Δ_full : Matrix {x // x ∈ st_comm.activeSet} {x // x ∈ st_comm.activeSet} ℂ :=
    Matrix.diagonal dA * diffSq * Matrix.diagonal dA
  have hΔ_full_op : Traces.OpNormLe Δ_full (P.C_A ^ 2 * (ε₂ * (2 * B_h + ε₂))) := by
    have h := SweepCommit.pullback_diag_congr_opNorm dA dA diffSq
      hCA_nn hCA_nn (fun i => (hleg.A_bounds i.1 (hsurv_sub i.2)).2.1)
      (fun i => (hleg.A_bounds i.1 (hsurv_sub i.2)).2.1) hcsq
    exact Traces.opNormLe_mono h (by ring_nf; exact le_rfl)
  let Δ_diag : Matrix {x // x ∈ st_comm.activeSet} {x // x ∈ st_comm.activeSet} ℂ :=
    Matrix.diagonal fun i =>
      (st_pre.t : ℂ) * ((st_comm.siteWdiag i.1) ^ 2 - (st_pre.siteWdiag i.1) ^ 2) - Δ_full i i
  have hΔ_diag_op : Traces.OpNormLe Δ_diag (st_pre.t * ε_diag + P.C_A ^ 2 * (ε₂ * (2 * B_h + ε₂))) := by
    refine Traces.opNormLe_diagonal _ (by positivity) fun i => ?_
    have h1 : ‖(st_pre.t : ℂ) * ((st_comm.siteWdiag i.1) ^ 2 - (st_pre.siteWdiag i.1) ^ 2)‖ ≤ st_pre.t * ε_diag := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      exact mul_le_mul_of_nonneg_left (hWdiag_diff i) ht0.le
    exact (norm_sub_le _ _).trans (add_le_add h1 (entry_norm_le_opNorm hΔ_full_op i i))
  have hK_split : st_comm.activeK - K_pre_R = Δ_full + Δ_diag := by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Δ_diag, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [ite_true, GlobalStageState.activeK, K_pre_R]
      change (st_pre.t : ℂ) * (st_comm.siteWdiag i.1) ^ 2 - (st_pre.t : ℂ) * (st_pre.siteWdiag i.1) ^ 2 = _
      ring
    · have hij' : (⟨i.1, hsurv_sub i.2⟩ : {x // x ∈ st_pre.activeSet}) ≠ ⟨j.1, hsurv_sub j.2⟩ :=
        fun h => hij (Subtype.ext (congrArg (fun a : {x // x ∈ st_pre.activeSet} => a.1) h))
      dsimp only [GlobalStageState.activeK, K_pre_R]
      rw [ite_eq_right hij, ite_eq_right hij', ite_eq_right hij, add_zero]
      simp only [Δ_full, diffSq, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, dA, h_out, h_in]
      rw [applySimultaneousCommit_siteA_surv st_pre P.σ η V_del failPending i.2,
        applySimultaneousCommit_siteA_surv st_pre P.σ η V_del failPending j.2]
      have hst : ((Real.sqrt st_pre.t : ℝ) : ℂ) ^ 2 = (st_pre.t : ℂ) := by exact_mod_cast Real.sq_sqrt ht0.le
      change (st_pre.t : ℂ) * st_pre.siteA i.1 * (st_comm.fullRes i.1 j.1) ^ 2 * st_pre.siteA j.1 -
          (st_pre.t : ℂ) * st_pre.siteA i.1 * (st_pre.fullRes i.1 j.1) ^ 2 * st_pre.siteA j.1 = _
      rw [mul_pow, mul_pow, hst]; ring
  have hK_diff : Traces.OpNormLe (st_comm.activeK - K_pre_R)
      (P.C_A ^ 2 * (ε₂ * (2 * B_h + ε₂)) + (st_pre.t * ε_diag + P.C_A ^ 2 * (ε₂ * (2 * B_h + ε₂)))) := by
    rw [hK_split]; exact Traces.opNormLe_add hΔ_full_op hΔ_diag_op
  have hB_eq : ((1 : ℂ) / 2) • (1 + st_comm.activeK) =
      ((1 : ℂ) / 2) • (1 + K_pre_R) + ((1 : ℂ) / 2) • (st_comm.activeK - K_pre_R) := by
    ext i j; simp; ring
  rw [hB_eq]
  have hhalf := Traces.opNormLe_smul ((1 : ℂ) / 2) hK_diff
  rw [show ‖((1 : ℂ) / 2)‖ = 1 / 2 by norm_num] at hhalf
  exact Traces.opNormLe_add hB_sub (Traces.opNormLe_mono hhalf (by ring_nf; exact le_rfl))

/-- **Post-Commit Fourth-Moment Cap**:
Wires `SweepCommit.commit_fourth_sum_propagation` to prove `st_comm.activeRowFourthSum i ≤ H_comm`. -/
theorem commit_survivor_fourth_cap (P : ScaleParams) (H : HorizonConfig P)
    (η : Torus3D H.L → Bool) (st_pre : GlobalStageState H.L)
    (hleg : LegalStageBoundary P H η st_pre)
    (V_del failPending : Finset (Torus3D H.L))
    {ε₄ H_pre1 H_comm : ℝ}
    (hH_pre : ∀ i : {x // x ∈ st_pre.activeSet}, st_pre.activeRowFourthSum i ≤ H_pre1)
    (hdh_l4 : ∀ i ∈ (applySimultaneousCommit st_pre P.σ η V_del failPending).activeSet,
      (st_pre.t ^ 2 * ∑ j ∈ (applySimultaneousCommit st_pre P.σ η V_del failPending).activeSet,
        ‖(applySimultaneousCommit st_pre P.σ η V_del failPending).fullRes i j - st_pre.fullRes i j‖ ^ 4) ^ (1 / 4 : ℝ) ≤ ε₄)
    (hHcomm_ge : (H_pre1 ^ (1 / 4 : ℝ) + P.C_A * ε₄) ^ 4 ≤ H_comm) :
    let st_comm := applySimultaneousCommit st_pre P.σ η V_del failPending
    ∀ i : {x // x ∈ st_comm.activeSet}, st_comm.activeRowFourthSum i ≤ H_comm := by
  intro st_comm i
  have ht0 : 0 < st_pre.t := hleg.t_eq ▸ H.clock_pos st_pre.stage
  have hCA_nn : 0 ≤ P.C_A := le_trans P.hcA_pos.le P.hcA_le
  have hsurv_sub : st_comm.activeSet ⊆ st_pre.activeSet := by
    rw [applySimultaneousCommit_activeSet]; exact Finset.sdiff_subset
  let u_in : Matrix {x // x ∈ st_comm.activeSet} {x // x ∈ st_comm.activeSet} ℂ :=
    fun a b => if b = a then 0 else
      ((Real.sqrt st_pre.t * Real.sqrt ‖st_pre.siteA a.1‖ * Real.sqrt ‖st_pre.siteA b.1‖ : ℝ) : ℂ) * st_pre.fullRes a.1 b.1
  let u_out : Matrix {x // x ∈ st_comm.activeSet} {x // x ∈ st_comm.activeSet} ℂ :=
    fun a b => if b = a then 0 else
      ((Real.sqrt st_pre.t * Real.sqrt ‖st_pre.siteA a.1‖ * Real.sqrt ‖st_pre.siteA b.1‖ : ℝ) : ℂ) * st_comm.fullRes a.1 b.1
  have hsqA : ∀ a b : {x // x ∈ st_comm.activeSet},
      (Real.sqrt st_pre.t * Real.sqrt ‖st_pre.siteA a.1‖ * Real.sqrt ‖st_pre.siteA b.1‖) ^ 2 =
        st_pre.t * ‖st_pre.siteA a.1‖ * ‖st_pre.siteA b.1‖ := fun a b => by
    rw [mul_pow, mul_pow, Real.sq_sqrt ht0.le, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _)]
  have hu_out_eq : st_comm.activeRowFourthSum i = ∑ j : {x // x ∈ st_comm.activeSet}, ‖u_out i j‖ ^ 4 := by
    unfold GlobalStageState.activeRowFourthSum
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · simp [hji, u_out]
    · have hij : i ≠ j := Ne.symm hji
      simp only [hji, ↓reduceIte, u_out, GlobalStageState.activeF, GlobalStageState.activeK, hij]
      rw [applySimultaneousCommit_siteA_surv st_pre P.σ η V_del failPending i.2,
        applySimultaneousCommit_siteA_surv st_pre P.σ η V_del failPending j.2]
      have hst : st_comm.t = st_pre.t := rfl; rw [hst]
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [show (Real.sqrt st_pre.t * Real.sqrt ‖st_pre.siteA i.1‖ * Real.sqrt ‖st_pre.siteA j.1‖ *
          ‖st_comm.fullRes i.1 j.1‖) ^ 4 =
          ((Real.sqrt st_pre.t * Real.sqrt ‖st_pre.siteA i.1‖ * Real.sqrt ‖st_pre.siteA j.1‖) ^ 2) ^ 2 *
          (‖st_comm.fullRes i.1 j.1‖ ^ 2) ^ 2 by ring, hsqA i j]; ring
  have hu_in_le : (∑ j : {x // x ∈ st_comm.activeSet}, ‖u_in i j‖ ^ 4) ^ (1 / 4 : ℝ) ≤ H_pre1 ^ (1 / 4 : ℝ) := by
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) 4) ?_ (by norm_num)
    have hsub_le : ∑ j : {x // x ∈ st_comm.activeSet}, ‖u_in i j‖ ^ 4 ≤
        st_pre.activeRowFourthSum ⟨i.1, hsurv_sub i.2⟩ := by
      unfold GlobalStageState.activeRowFourthSum
      let g : Torus3D H.L → ℝ := fun x =>
        if x = i.1 then 0 else (st_pre.t * ‖st_pre.siteA i.1‖ * ‖st_pre.fullRes i.1 x‖ ^ 2 * ‖st_pre.siteA x‖) ^ 2
      have h1 : ∑ j : {x // x ∈ st_comm.activeSet}, ‖u_in i j‖ ^ 4 = ∑ x ∈ st_comm.activeSet, g x := by
        rw [← Finset.sum_coe_sort st_comm.activeSet g]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [u_in, g]
        by_cases hji : j = i
        · subst hji; simp
        · have hji1 : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
          simp only [hji, hji1, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          rw [mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsqA i j]; ring
      have h2 : ∑ j : {x // x ∈ st_pre.activeSet},
            (if j = ⟨i.1, hsurv_sub i.2⟩ then (0 : ℝ) else (st_pre.activeF ⟨i.1, hsurv_sub i.2⟩ j) ^ 2) =
          ∑ x ∈ st_pre.activeSet, g x := by
        rw [← Finset.sum_coe_sort st_pre.activeSet g]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [g]
        by_cases hji : j = ⟨i.1, hsurv_sub i.2⟩
        · subst hji; simp
        · have hji1 : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
          have hij : (⟨i.1, hsurv_sub i.2⟩ : {x // x ∈ st_pre.activeSet}) ≠ j := Ne.symm hji
          simp only [hji, hji1, ↓reduceIte, GlobalStageState.activeF, GlobalStageState.activeK, hij,
            norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      rw [h1, h2]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsurv_sub fun x _ _ => by dsimp only [g]; split_ifs <;> positivity
    exact hsub_le.trans (hH_pre ⟨i.1, hsurv_sub i.2⟩)
  have hud_le : (∑ j : {x // x ∈ st_comm.activeSet}, ‖u_out i j - u_in i j‖ ^ 4) ^ (1 / 4 : ℝ) ≤ P.C_A * ε₄ := by
    have hsum4 : ∑ j : {x // x ∈ st_comm.activeSet}, ‖u_out i j - u_in i j‖ ^ 4 ≤
        P.C_A ^ 4 * (st_pre.t ^ 2 * ∑ j ∈ st_comm.activeSet, ‖st_comm.fullRes i.1 j - st_pre.fullRes i.1 j‖ ^ 4) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_coe_sort st_comm.activeSet]
      refine Finset.sum_le_sum fun j _ => ?_
      dsimp only [u_out, u_in]
      by_cases hji : j = i
      · simp only [hji, ↓reduceIte, sub_self, norm_zero, zero_pow (by norm_num : 4 ≠ 0)]; positivity
      · simp only [hji, ↓reduceIte, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        have hAi : ‖st_pre.siteA i.1‖ ≤ P.C_A := (hleg.A_bounds i.1 (hsurv_sub i.2)).2.1
        have hAj : ‖st_pre.siteA j.1‖ ≤ P.C_A := (hleg.A_bounds j.1 (hsurv_sub j.2)).2.1
        have hA4 : (‖st_pre.siteA i.1‖ * ‖st_pre.siteA j.1‖) ^ 2 ≤ P.C_A ^ 4 :=
          (pow_le_pow_left₀ (by positivity) (mul_le_mul hAi hAj (norm_nonneg _) hCA_nn) 2).trans_eq (by ring)
        rw [mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsqA i j]
        calc (st_pre.t * ‖st_pre.siteA i.1‖ * ‖st_pre.siteA j.1‖) ^ 2 *
              ‖st_comm.fullRes i.1 j.1 - st_pre.fullRes i.1 j.1‖ ^ 4
            = (‖st_pre.siteA i.1‖ * ‖st_pre.siteA j.1‖) ^ 2 *
                (st_pre.t ^ 2 * ‖st_comm.fullRes i.1 j.1 - st_pre.fullRes i.1 j.1‖ ^ 4) := by ring
          _ ≤ P.C_A ^ 4 * (st_pre.t ^ 2 * ‖st_comm.fullRes i.1 j.1 - st_pre.fullRes i.1 j.1‖ ^ 4) :=
              mul_le_mul_of_nonneg_right hA4 (by positivity)
    calc (∑ j : {x // x ∈ st_comm.activeSet}, ‖u_out i j - u_in i j‖ ^ 4) ^ (1 / 4 : ℝ)
        ≤ (P.C_A ^ 4 * (st_pre.t ^ 2 * ∑ j ∈ st_comm.activeSet,
            ‖st_comm.fullRes i.1 j - st_pre.fullRes i.1 j‖ ^ 4)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) 4) hsum4 (by norm_num)
      _ = (P.C_A ^ 4) ^ (1 / 4 : ℝ) *
            (st_pre.t ^ 2 * ∑ j ∈ st_comm.activeSet,
              ‖st_comm.fullRes i.1 j - st_pre.fullRes i.1 j‖ ^ 4) ^ (1 / 4 : ℝ) :=
          Real.mul_rpow (pow_nonneg hCA_nn 4) (by positivity)
      _ = P.C_A * (st_pre.t ^ 2 * ∑ j ∈ st_comm.activeSet,
            ‖st_comm.fullRes i.1 j - st_pre.fullRes i.1 j‖ ^ 4) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hCA_nn]; norm_num
      _ ≤ P.C_A * ε₄ := mul_le_mul_of_nonneg_left (hdh_l4 i.1 i.2) hCA_nn
  have hprop := SweepCommit.commit_fourth_sum_propagation u_in u_out i hu_in_le hud_le
  rw [hu_out_eq]
  have hnn : 0 ≤ ∑ j : {x // x ∈ st_comm.activeSet}, ‖u_out i j‖ ^ 4 :=
    Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) 4
  have hpow4 : ((∑ j : {x // x ∈ st_comm.activeSet}, ‖u_out i j‖ ^ 4) ^ (1 / 4 : ℝ)) ^ 4 =
      ∑ j : {x // x ∈ st_comm.activeSet}, ‖u_out i j‖ ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
  rw [← hpow4]
  exact (pow_le_pow_left₀ (Real.rpow_nonneg hnn _) hprop 4).trans hHcomm_ge

/-- **Post-Commit Weighted Defect Bound**:
Wires `SweepCommit.commit_weighted_defect_bound` + `SweepCommit.commit_exponent_margins` to bound
`S_comm i ≤ (2 C_F C_b² + 2 A_max √2 √C_a) t^{0.60 δ} + ε_S_far` on any post-commit state `st_comm`. -/
theorem commit_survivor_weighted_defect {L : ℕ} [NeZero L]
    (st_comm : GlobalStageState L)
    {C_F A_max C_a C_b ε_S_far H_comm : ℝ}
    (ht0 : 0 < st_comm.t) (ht1 : st_comm.t ≤ 1)
    (hCF : 0 ≤ C_F) (hAmax : 0 ≤ A_max) (hCa : 0 ≤ C_a) (hCb : 0 ≤ C_b)
    (hfourth_ok : ∀ i : {x // x ∈ st_comm.activeSet}, st_comm.activeRowFourthSum i ≤ H_comm)
    (hHcomm_t : H_comm ≤ 2 * st_comm.t ^ (1 + Freedman.deltaPar))
    (hF_row1 : ∀ i : {x // x ∈ st_comm.activeSet},
      ∑ j : {x // x ∈ st_comm.activeSet}, (if j = i then (0 : ℝ) else st_comm.activeF i j) ≤ C_F)
    (hnear_split : ∀ i : {x // x ∈ st_comm.activeSet},
      let N_i : Finset {x // x ∈ st_comm.activeSet} :=
        Finset.univ.filter (fun j => (ResetGeom.torusL1Dist L i.1 j.1 : ℝ) ≤ st_comm.t ^ (-3 : ℝ))
      (∑ j ∈ N_iᶜ, (if j = i then (0 : ℝ) else st_comm.activeF i j * ‖st_comm.siteU j.1‖ ^ 2)) ≤ ε_S_far ∧
      ∃ a b : {x // x ∈ st_comm.activeSet} → ℂ,
        (∀ j ∈ N_i, st_comm.siteU j.1 = a j + b j) ∧
        (∀ j ∈ N_i, ‖a j‖ ≤ A_max) ∧
        (∑ j ∈ N_i, ‖a j‖ ^ 2 ≤ C_a * st_comm.t ^ (-(1 : ℝ) + Freedman.ePar - Freedman.nuPar)) ∧
        (∀ j ∈ N_i, ‖b j‖ ≤ C_b * st_comm.t ^ ((31 / 100 : ℝ) * Freedman.deltaPar))) :
    ∀ i : {x // x ∈ st_comm.activeSet},
      st_comm.activeWeightedDefect i ≤
        (2 * C_F * C_b ^ 2 + 2 * A_max * Real.sqrt 2 * Real.sqrt C_a) *
          st_comm.t ^ ((60 / 100 : ℝ) * Freedman.deltaPar) + ε_S_far := by
  intro i
  let N_i : Finset {x // x ∈ st_comm.activeSet} :=
    Finset.univ.filter (fun j => (ResetGeom.torusL1Dist L i.1 j.1 : ℝ) ≤ st_comm.t ^ (-3 : ℝ))
  rcases hnear_split i with ⟨hfar_S, a, b, hsp, ha_max, ha_l2, hb_max⟩
  have hsplit_sum : st_comm.activeWeightedDefect i =
      (∑ j ∈ N_i, if j = i then (0 : ℝ) else st_comm.activeF i j * ‖st_comm.siteU j.1‖ ^ 2) +
      (∑ j ∈ N_iᶜ, if j = i then (0 : ℝ) else st_comm.activeF i j * ‖st_comm.siteU j.1‖ ^ 2) := by
    unfold GlobalStageState.activeWeightedDefect
    exact (Finset.sum_add_sum_compl N_i _).symm
  let F_row : {x // x ∈ N_i} → ℝ := fun j => if j.1 = i then 0 else st_comm.activeF i j.1
  have hF_nn : ∀ j : {x // x ∈ N_i}, 0 ≤ F_row j := fun j => by
    dsimp only [F_row]; split_ifs; exact le_rfl; exact norm_nonneg _
  have hF1 : ∑ j : {x // x ∈ N_i}, F_row j ≤ C_F := by
    calc ∑ j : {x // x ∈ N_i}, F_row j
        = ∑ j ∈ N_i, if j = i then (0 : ℝ) else st_comm.activeF i j :=
            Finset.sum_coe_sort N_i (fun j => if j = i then (0 : ℝ) else st_comm.activeF i j)
      _ ≤ ∑ j : {x // x ∈ st_comm.activeSet}, if j = i then (0 : ℝ) else st_comm.activeF i j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ N_i) fun j _ _ => by
            split_ifs; exact le_rfl; exact norm_nonneg _
      _ ≤ C_F := hF_row1 i
  have hF2 : ∑ j : {x // x ∈ N_i}, (F_row j) ^ 2 ≤ 2 * st_comm.t ^ (1 + Freedman.deltaPar) := by
    calc ∑ j : {x // x ∈ N_i}, (F_row j) ^ 2
        = ∑ j ∈ N_i, if j = i then (0 : ℝ) else (st_comm.activeF i j) ^ 2 := by
            rw [← Finset.sum_coe_sort N_i (fun j => if j = i then (0 : ℝ) else (st_comm.activeF i j) ^ 2)]
            exact Finset.sum_congr rfl fun j _ => by dsimp only [F_row]; split_ifs <;> simp
      _ ≤ st_comm.activeRowFourthSum i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ N_i) fun j _ _ => by
            split_ifs; exact le_rfl; exact sq_nonneg _
      _ ≤ H_comm := hfourth_ok i
      _ ≤ 2 * st_comm.t ^ (1 + Freedman.deltaPar) := hHcomm_t
  have hnear_bd := SweepCommit.commit_weighted_defect_bound F_row
    (fun j : {x // x ∈ N_i} => a j.1) (fun j : {x // x ∈ N_i} => b j.1)
    hF_nn (by positivity : 0 ≤ 2 * st_comm.t ^ (1 + Freedman.deltaPar)) hAmax
    (by positivity : 0 ≤ C_a * st_comm.t ^ (-(1 : ℝ) + Freedman.ePar - Freedman.nuPar))
    (by positivity : 0 ≤ C_b * st_comm.t ^ ((31 / 100 : ℝ) * Freedman.deltaPar))
    hF1 hF2 (fun j => ha_max j.1 j.2)
    (by rw [Finset.sum_coe_sort N_i (fun j => ‖a j‖ ^ 2)]; exact ha_l2)
    (fun j => hb_max j.1 j.2)
  have hnear_eq : (∑ j ∈ N_i, if j = i then (0 : ℝ) else st_comm.activeF i j * ‖st_comm.siteU j.1‖ ^ 2) =
      ∑ j : {x // x ∈ N_i}, F_row j * ‖a j.1 + b j.1‖ ^ 2 := by
    rw [← Finset.sum_coe_sort N_i (fun j => if j = i then (0 : ℝ) else st_comm.activeF i j * ‖st_comm.siteU j.1‖ ^ 2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [F_row]; rw [hsp j.1 j.2]; split_ifs <;> simp
  have hmarg := SweepCommit.commit_exponent_margins
  have hpow_le : ∀ {α β : ℝ}, β ≤ α → st_comm.t ^ α ≤ st_comm.t ^ β := fun h =>
    Real.rpow_le_rpow_of_exponent_ge ht0 ht1 h
  have hb_exp : (C_b * st_comm.t ^ ((31 / 100 : ℝ) * Freedman.deltaPar)) ^ 2 ≤
      C_b ^ 2 * st_comm.t ^ ((60 / 100 : ℝ) * Freedman.deltaPar) := by
    rw [mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C_b)
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    exact hpow_le (by have := hmarg.2.2.2.2.2.2.2.1; push_cast; linarith)
  have ha_exp : Real.sqrt (2 * st_comm.t ^ (1 + Freedman.deltaPar)) *
      Real.sqrt (C_a * st_comm.t ^ (-(1 : ℝ) + Freedman.ePar - Freedman.nuPar)) ≤
      Real.sqrt 2 * Real.sqrt C_a * st_comm.t ^ ((60 / 100 : ℝ) * Freedman.deltaPar) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul hCa,
      Real.sqrt_eq_rpow (st_comm.t ^ (1 + Freedman.deltaPar)),
      Real.sqrt_eq_rpow (st_comm.t ^ (-(1 : ℝ) + Freedman.ePar - Freedman.nuPar)),
      ← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le]
    have hmul : st_comm.t ^ ((1 + Freedman.deltaPar) * (1 / 2 : ℝ)) *
        st_comm.t ^ ((-(1 : ℝ) + Freedman.ePar - Freedman.nuPar) * (1 / 2 : ℝ)) =
        st_comm.t ^ (Freedman.deltaPar / 2 + (Freedman.ePar - Freedman.nuPar) / 2) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have h1 := hpow_le hmarg.2.2.2.2.2.2.2.2.2.1.le
    calc Real.sqrt 2 * st_comm.t ^ ((1 + Freedman.deltaPar) * (1 / 2 : ℝ)) *
          (Real.sqrt C_a * st_comm.t ^ ((-(1 : ℝ) + Freedman.ePar - Freedman.nuPar) * (1 / 2 : ℝ)))
        = Real.sqrt 2 * Real.sqrt C_a * (st_comm.t ^ ((1 + Freedman.deltaPar) * (1 / 2 : ℝ)) *
            st_comm.t ^ ((-(1 : ℝ) + Freedman.ePar - Freedman.nuPar) * (1 / 2 : ℝ))) := by ring
      _ = Real.sqrt 2 * Real.sqrt C_a * st_comm.t ^ (Freedman.deltaPar / 2 + (Freedman.ePar - Freedman.nuPar) / 2) := by rw [hmul]
      _ ≤ Real.sqrt 2 * Real.sqrt C_a * st_comm.t ^ ((60 / 100 : ℝ) * Freedman.deltaPar) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [hsplit_sum, hnear_eq]
  have h1 := mul_le_mul_of_nonneg_left hb_exp (by positivity : 0 ≤ 2 * C_F)
  have h2 := mul_le_mul_of_nonneg_left ha_exp (by positivity : 0 ≤ 2 * A_max)
  linarith

/-- **Combined Post-Commit Lag, Shifted Cap, Fourth-Moment Cap & Weighted Defect**. -/
theorem commit_survivor_K_fourth_and_defect (P : ScaleParams) (H : HorizonConfig P)
    (η : Torus3D H.L → Bool) (st_pre : GlobalStageState H.L)
    (hleg : LegalStageBoundary P H η st_pre)
    (V_del failPending : Finset (Torus3D H.L))
    (hcomm_invL : (applySimultaneousCommit st_pre P.σ η V_del failPending).fullRes *
      (applySimultaneousCommit st_pre P.σ η V_del failPending).fullOp = 1)
    {B_h ε₂ ε₄ ε_diag H_pre1 ρ_pre1 C_F A_max C_a C_b ε_S_far H_comm : ℝ}
    (hBh : 0 ≤ B_h) (hε₂ : 0 ≤ ε₂) (hεd : 0 ≤ ε_diag)
    (hCF : 0 ≤ C_F) (hAmax : 0 ≤ A_max) (hCa : 0 ≤ C_a) (hCb : 0 ≤ C_b)
    (ht1 : st_pre.t ≤ 1)
    (hB_pre : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + st_pre.activeK)) ρ_pre1)
    (hH_pre : ∀ i : {x // x ∈ st_pre.activeSet}, st_pre.activeRowFourthSum i ≤ H_pre1)
    (hin_l2 : ∀ i ∈ (applySimultaneousCommit st_pre P.σ η V_del failPending).activeSet,
      Real.sqrt (st_pre.t * ∑ j ∈ (applySimultaneousCommit st_pre P.σ η V_del failPending).activeSet,
        ‖st_pre.fullRes i j‖ ^ 2) ≤ B_h)
    (hdh_l2 : ∀ i ∈ (applySimultaneousCommit st_pre P.σ η V_del failPending).activeSet,
      Real.sqrt (st_pre.t * ∑ j ∈ (applySimultaneousCommit st_pre P.σ η V_del failPending).activeSet,
        ‖(applySimultaneousCommit st_pre P.σ η V_del failPending).fullRes i j - st_pre.fullRes i j‖ ^ 2) ≤ ε₂)
    (hdh_l4 : ∀ i ∈ (applySimultaneousCommit st_pre P.σ η V_del failPending).activeSet,
      (st_pre.t ^ 2 * ∑ j ∈ (applySimultaneousCommit st_pre P.σ η V_del failPending).activeSet,
        ‖(applySimultaneousCommit st_pre P.σ η V_del failPending).fullRes i j - st_pre.fullRes i j‖ ^ 4) ^ (1 / 4 : ℝ) ≤ ε₄)
    (hdiag_diff : ∀ i ∈ (applySimultaneousCommit st_pre P.σ η V_del failPending).activeSet,
      ‖(applySimultaneousCommit st_pre P.σ η V_del failPending).fullRes i i - st_pre.fullRes i i‖ ≤ ε_diag)
    (hF_row1 : ∀ i : {x // x ∈ (applySimultaneousCommit st_pre P.σ η V_del failPending).activeSet},
      ∑ j : {x // x ∈ (applySimultaneousCommit st_pre P.σ η V_del failPending).activeSet},
        (if j = i then (0 : ℝ) else (applySimultaneousCommit st_pre P.σ η V_del failPending).activeF i j) ≤ C_F)
    (hnear_split : ∀ i : {x // x ∈ (applySimultaneousCommit st_pre P.σ η V_del failPending).activeSet},
      let st_comm := applySimultaneousCommit st_pre P.σ η V_del failPending
      let N_i : Finset {x // x ∈ st_comm.activeSet} :=
        Finset.univ.filter (fun j => (ResetGeom.torusL1Dist H.L i.1 j.1 : ℝ) ≤ st_pre.t ^ (-3 : ℝ))
      (∑ j ∈ N_iᶜ, (if j = i then (0 : ℝ) else st_comm.activeF i j * ‖st_comm.siteU j.1‖ ^ 2)) ≤ ε_S_far ∧
      ∃ a b : {x // x ∈ st_comm.activeSet} → ℂ,
        (∀ j ∈ N_i, st_comm.siteU j.1 = a j + b j) ∧
        (∀ j ∈ N_i, ‖a j‖ ≤ A_max) ∧
        (∑ j ∈ N_i, ‖a j‖ ^ 2 ≤ C_a * st_pre.t ^ (-(1 : ℝ) + Freedman.ePar - Freedman.nuPar)) ∧
        (∀ j ∈ N_i, ‖b j‖ ≤ C_b * st_pre.t ^ ((31 / 100 : ℝ) * Freedman.deltaPar)))
    (hHcomm_ge : (H_pre1 ^ (1 / 4 : ℝ) + P.C_A * ε₄) ^ 4 ≤ H_comm)
    (hHcomm_t : H_comm ≤ 2 * st_pre.t ^ (1 + Freedman.deltaPar))
    (hWdiag_diff : ∀ i : {x // x ∈ (applySimultaneousCommit st_pre P.σ η V_del failPending).activeSet},
      let st_comm := applySimultaneousCommit st_pre P.σ η V_del failPending
      ‖(st_comm.siteWdiag i.1) ^ 2 - (st_pre.siteWdiag i.1) ^ 2‖ ≤ ε_diag) :
    let st_comm := applySimultaneousCommit st_pre P.σ η V_del failPending
    (∀ i ∈ st_comm.activeSet, ‖st_comm.siteU i‖ ≤ P.C_A * ε_diag) ∧
    Traces.OpNormLe (((1 : ℂ) / 2) • (1 + st_comm.activeK))
      (ρ_pre1 + (P.C_A ^ 2 * (ε₂ * (2 * B_h + ε₂)) +
        (st_pre.t * ε_diag + P.C_A ^ 2 * (ε₂ * (2 * B_h + ε₂)))) / 2) ∧
    (∀ i : {x // x ∈ st_comm.activeSet}, st_comm.activeRowFourthSum i ≤ H_comm) ∧
    (∀ i : {x // x ∈ st_comm.activeSet},
      st_comm.activeWeightedDefect i ≤
        (2 * C_F * C_b ^ 2 + 2 * A_max * Real.sqrt 2 * Real.sqrt C_a) *
          st_pre.t ^ ((60 / 100 : ℝ) * Freedman.deltaPar) + ε_S_far) := by
  intro st_comm
  have ht0 : 0 < st_pre.t := hleg.t_eq ▸ H.clock_pos st_pre.stage
  have hsurv_sub : st_comm.activeSet ⊆ st_pre.activeSet := by
    rw [applySimultaneousCommit_activeSet]; exact Finset.sdiff_subset
  have hlag : ∀ i ∈ st_comm.activeSet, ‖st_comm.siteU i‖ ≤ P.C_A * ε_diag := fun i hi => by
    rw [applySimultaneousCommit_siteU_surv st_pre P.σ η V_del failPending hi (hleg.exact_reset i (hsurv_sub hi)), norm_mul]
    exact mul_le_mul (hleg.A_bounds i (hsurv_sub hi)).2.1 (hdiag_diff i hi) (norm_nonneg _) (le_trans P.hcA_pos.le P.hcA_le)
  have h4 := commit_survivor_fourth_cap P H η st_pre hleg V_del failPending hH_pre hdh_l4 hHcomm_ge
  exact ⟨hlag,
    commit_survivor_shifted_cap P H η st_pre hleg V_del failPending hcomm_invL hBh hε₂ hεd hB_pre hin_l2 hdh_l2 hWdiag_diff,
    h4,
    commit_survivor_weighted_defect st_comm ht0 ht1 hCF hAmax hCa hCb h4 hHcomm_t hF_row1 hnear_split⟩

/-! ### 3D. Discrete Cutoff, `t^{-4}` Cube Tiling & Simultaneous Real Form Comparison -/

/-- 1D piecewise-linear tent cutoff on `Fin (6 * R)`: `0` at both boundary endpoints `0` and
`6 * R - 1`, `1` on `[R, 5 * R)`, and Lipschitz `≤ 1 / R`. -/
def tent1D (R : ℕ) (k : Fin (6 * R)) : ℝ :=
  min 1 (min ((k.val : ℝ) / (R : ℝ)) (((6 * R - 1 - k.val : ℕ) : ℝ) / (R : ℝ)))

private lemma tent1D_bounds {R : ℕ} (hR : 1 ≤ R) (k : Fin (6 * R)) :
    0 ≤ tent1D R k ∧ tent1D R k ≤ 1 := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  unfold tent1D
  exact ⟨le_min zero_le_one (le_min (div_nonneg (Nat.cast_nonneg _) hRpos.le)
    (div_nonneg (Nat.cast_nonneg _) hRpos.le)), min_le_left _ _⟩

private lemma tent1D_eq_one {R : ℕ} (hR : 1 ≤ R) {k : Fin (6 * R)} (hlo : R ≤ k.val) (hhi : k.val < 5 * R) :
    tent1D R k = 1 := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  unfold tent1D; apply min_eq_left; refine le_min ?_ ?_
  · exact (one_le_div hRpos).mpr (by exact_mod_cast hlo)
  · exact (one_le_div hRpos).mpr (by exact_mod_cast (show R ≤ 6 * R - 1 - k.val by omega))

private lemma tent1D_bdy_zero {R : ℕ} (hR : 1 ≤ R) :
    tent1D R ⟨0, by omega⟩ = 0 ∧ tent1D R ⟨6 * R - 1, by omega⟩ = 0 := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  unfold tent1D; constructor
  · rw [Nat.cast_zero, zero_div, min_eq_left (div_nonneg (Nat.cast_nonneg _) hRpos.le), min_eq_right zero_le_one]
  · rw [Nat.sub_self, Nat.cast_zero, zero_div, min_eq_right (div_nonneg (Nat.cast_nonneg _) hRpos.le), min_eq_right zero_le_one]

private lemma tent1D_lip {R : ℕ} (hR : 1 ≤ R) (i : Fin (6 * R - 1)) :
    |tent1D R ⟨i.val + 1, by omega⟩ - tent1D R ⟨i.val, by omega⟩| ≤ 1 / (R : ℝ) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have h1_le : ∀ a b c d : ℝ, min a b - min c d ≤ max |a - c| |b - d| := fun a b c d => by
    rcases le_total c d with hcd | hdc
    · rw [min_eq_left hcd]; exact (sub_le_sub_right (min_le_left a b) c).trans ((le_abs_self _).trans (le_max_left _ _))
    · rw [min_eq_right hdc]; exact (sub_le_sub_right (min_le_right a b) d).trans ((le_abs_self _).trans (le_max_right _ _))
  have h1 : ∀ a b c d : ℝ, |min a b - min c d| ≤ max |a - c| |b - d| := fun a b c d =>
    abs_le.mpr ⟨by have := h1_le c d a b; rw [abs_sub_comm c a, abs_sub_comm d b] at this; linarith, h1_le a b c d⟩
  unfold tent1D
  have ha : |((i.val + 1 : ℕ) : ℝ) / (R : ℝ) - (i.val : ℝ) / (R : ℝ)| = 1 / (R : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_cancel_left, abs_of_pos (div_pos one_pos hRpos)]
  have hb : |((6 * R - 1 - (i.val + 1) : ℕ) : ℝ) / (R : ℝ) - ((6 * R - 1 - i.val : ℕ) : ℝ) / (R : ℝ)| = 1 / (R : ℝ) := by
    have hnat : 6 * R - 1 - i.val = (6 * R - 1 - (i.val + 1)) + 1 := by omega
    rw [hnat, Nat.cast_add, Nat.cast_one, ← sub_div, sub_add_cancel_left, neg_div, abs_neg,
      abs_of_pos (div_pos one_pos hRpos)]
  have hm1 := h1 1 (min (((i.val + 1 : ℕ) : ℝ) / (R : ℝ)) (((6 * R - 1 - (i.val + 1) : ℕ) : ℝ) / (R : ℝ)))
    1 (min ((i.val : ℝ) / (R : ℝ)) (((6 * R - 1 - i.val : ℕ) : ℝ) / (R : ℝ)))
  have hm2 := h1 (((i.val + 1 : ℕ) : ℝ) / (R : ℝ)) (((6 * R - 1 - (i.val + 1) : ℕ) : ℝ) / (R : ℝ))
    ((i.val : ℝ) / (R : ℝ)) (((6 * R - 1 - i.val : ℕ) : ℝ) / (R : ℝ))
  rw [sub_self, abs_zero] at hm1; rw [ha, hb, max_self] at hm2
  exact hm1.trans (max_le (div_nonneg zero_le_one hRpos.le) hm2)

/-- 3D product tent cutoff on `Cube3D (6 * R)`. -/
def tent3D (R : ℕ) (u : SweepCommit.Cube3D (6 * R)) : ℝ :=
  tent1D R (u 0) * tent1D R (u 1) * tent1D R (u 2)

/-- Injection of `Cube3D (6 * R)` into `Torus3D L` anchored at corner `x₀`. -/
def embedCube6 (L R : ℕ) (x₀ : Torus3D L) (u : SweepCommit.Cube3D (6 * R)) : Torus3D L :=
  fun d => x₀ d + ((u d).val : ZMod L)

lemma embedCube6_injective {L R : ℕ} [NeZero L] (hL : 6 * R < L) (x₀ : Torus3D L) :
    Function.Injective (embedCube6 L R x₀) := by
  intro u v heq; funext d; apply Fin.ext
  have hcast : ((u d).val : ZMod L) = ((v d).val : ZMod L) := add_left_cancel (congrFun heq d)
  have hv := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (lt_trans (u d).isLt hL),
    ZMod.val_natCast_of_lt (lt_trans (v d).isLt hL)] at hv
  exact hv

private def tentCutoffFn {L R : ℕ} (x₀ : Torus3D L) (vE : SweepCommit.Cube3D (6 * R) → ℂ) : Torus3D L → ℂ :=
  fun x => if h : ∃ u : SweepCommit.Cube3D (6 * R), embedCube6 L R x₀ u = x then
    ((tent3D R (Classical.choose h) : ℝ) : ℂ) * (vE (Classical.choose h) - SweepCommit.cubeMean vE) else 0

private lemma tentCutoffFn_emb {L R : ℕ} [NeZero L] (hL : 6 * R < L) (x₀ : Torus3D L)
    (vE : SweepCommit.Cube3D (6 * R) → ℂ) (u : SweepCommit.Cube3D (6 * R)) :
    tentCutoffFn x₀ vE (embedCube6 L R x₀ u) = ((tent3D R u : ℝ) : ℂ) * (vE u - SweepCommit.cubeMean vE) := by
  dsimp only [tentCutoffFn]
  have hex : ∃ u', embedCube6 L R x₀ u' = embedCube6 L R x₀ u := ⟨u, rfl⟩
  rw [dite_eq_left hex, embedCube6_injective hL x₀ (Classical.choose_spec hex)]

/-- **Cutoff Gradient Bound**: `torusGradNormSq L (tentCutoffFn x₀ vE) ≤ 650 * cubeGradSq vE`. -/
private lemma tent_cutoff_grad_le {L R : ℕ} [NeZero L] (hR : 1 ≤ R) (hL : 6 * R < L)
    (x₀ : Torus3D L) (vE : SweepCommit.Cube3D (6 * R) → ℂ) :
    TrialUpdates.torusGradNormSq L (tentCutoffFn x₀ vE) ≤ 650 * SweepCommit.cubeGradSq vE := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hinj := embedCube6_injective hL x₀
  let vbarE : ℂ := SweepCommit.cubeMean vE
  let w : Torus3D L → ℂ := tentCutoffFn x₀ vE
  have hw_emb : ∀ u, w (embedCube6 L R x₀ u) = ((tent3D R u : ℝ) : ℂ) * (vE u - vbarE) :=
    tentCutoffFn_emb hL x₀ vE
  have hw_out : ∀ x, (¬ ∃ u, embedCube6 L R x₀ u = x) → w x = 0 := fun x hx => by
    dsimp only [w, tentCutoffFn]; rw [dite_eq_right hx]
  have htent_bdy : ∀ (u : SweepCommit.Cube3D (6 * R)) (d : Fin 3),
      ((u d).val = 0 ∨ (u d).val = 6 * R - 1) → tent3D R u = 0 := fun u d hd => by
    have h1 : tent1D R (u d) = 0 := by
      rcases hd with h0 | htop
      · rw [show u d = ⟨0, by omega⟩ from Fin.ext h0]; exact (tent1D_bdy_zero hR).1
      · rw [show u d = ⟨6 * R - 1, by omega⟩ from Fin.ext htop]; exact (tent1D_bdy_zero hR).2
    unfold tent3D
    match d with
    | ⟨0, _⟩ => rw [show u 0 = u ⟨0, by omega⟩ from rfl, h1, zero_mul, zero_mul]
    | ⟨1, _⟩ => rw [show u 1 = u ⟨1, by omega⟩ from rfl, h1, mul_zero, zero_mul]
    | ⟨2, _⟩ => rw [show u 2 = u ⟨2, by omega⟩ from rfl, h1, mul_zero]
  have htb := fun (k : Fin (6 * R)) => tent1D_bounds hR k
  have hp1 : ∀ a b : Fin (6 * R), |tent1D R a * tent1D R b| ≤ 1 := fun a b => by
    rw [abs_of_nonneg (mul_nonneg (htb a).1 (htb b).1)]
    exact (mul_le_mul (htb a).2 (htb b).2 (htb b).1 zero_le_one).trans (by norm_num)
  have hstep_coord : ∀ (u : SweepCommit.Cube3D (6 * R)) (d : Fin 3) (hnext : (u d).val + 1 < 6 * R),
      let u' : SweepCommit.Cube3D (6 * R) := Function.update u d ⟨(u d).val + 1, hnext⟩
      embedCube6 L R x₀ u + TrialUpdates.torusBasis L d = embedCube6 L R x₀ u' ∧
      ‖w (embedCube6 L R x₀ u') - w (embedCube6 L R x₀ u)‖ ^ 2 ≤
        2 * ‖vE u' - vE u‖ ^ 2 + (2 / (R : ℝ) ^ 2) * ‖vE u - vbarE‖ ^ 2 := by
    intro u d hnext u'
    have hemb : embedCube6 L R x₀ u + TrialUpdates.torusBasis L d = embedCube6 L R x₀ u' := by
      funext j; simp only [Pi.add_apply, embedCube6, TrialUpdates.torusBasis, u']
      by_cases hjd : j = d
      · subst hjd; simp only [ite_true, Function.update_self]; push_cast; ring
      · simp only [ite_eq_right hjd, Function.update_of_ne hjd, add_zero]
    refine ⟨hemb, ?_⟩
    rw [hw_emb u', hw_emb u]
    have hsplit : ((tent3D R u' : ℝ) : ℂ) * (vE u' - vbarE) - ((tent3D R u : ℝ) : ℂ) * (vE u - vbarE) =
        ((tent3D R u' : ℝ) : ℂ) * (vE u' - vE u) +
        (((tent3D R u' - tent3D R u : ℝ) : ℂ)) * (vE u - vbarE) := by push_cast; ring
    rw [hsplit]
    have htu'_le1 : |tent3D R u'| ≤ 1 := by
      unfold tent3D; rw [abs_of_nonneg (mul_nonneg (mul_nonneg (htb _).1 (htb _).1) (htb _).1)]
      have h01 : tent1D R (u' 0) * tent1D R (u' 1) ≤ 1 :=
        (mul_le_mul (htb _).2 (htb _).2 (htb _).1 zero_le_one).trans (by norm_num)
      exact (mul_le_mul h01 (htb _).2 (htb _).1 zero_le_one).trans (by norm_num)
    have hdtent : |tent3D R u' - tent3D R u| ≤ 1 / (R : ℝ) := by
      have hlip1 := tent1D_lip hR ⟨(u d).val, by omega⟩
      unfold tent3D; fin_cases d
      · have h0 : u' 0 = ⟨(u 0).val + 1, hnext⟩ := by simp [u']
        have h1 : u' 1 = u 1 := by simp [u']
        have h2 : u' 2 = u 2 := by simp [u']
        rw [h0, h1, h2, show tent1D R ⟨(u 0).val + 1, hnext⟩ * tent1D R (u 1) * tent1D R (u 2) -
            tent1D R (u 0) * tent1D R (u 1) * tent1D R (u 2) =
            (tent1D R ⟨(u 0).val + 1, hnext⟩ - tent1D R (u 0)) * (tent1D R (u 1) * tent1D R (u 2)) by ring, abs_mul]
        exact (mul_le_mul hlip1 (hp1 (u 1) (u 2)) (abs_nonneg _) (by positivity)).trans (by linarith)
      · have h0 : u' 0 = u 0 := by simp [u']
        have h1 : u' 1 = ⟨(u 1).val + 1, hnext⟩ := by simp [u']
        have h2 : u' 2 = u 2 := by simp [u']
        rw [h0, h1, h2, show tent1D R (u 0) * tent1D R ⟨(u 1).val + 1, hnext⟩ * tent1D R (u 2) -
            tent1D R (u 0) * tent1D R (u 1) * tent1D R (u 2) =
            (tent1D R ⟨(u 1).val + 1, hnext⟩ - tent1D R (u 1)) * (tent1D R (u 0) * tent1D R (u 2)) by ring, abs_mul]
        exact (mul_le_mul hlip1 (hp1 (u 0) (u 2)) (abs_nonneg _) (by positivity)).trans (by linarith)
      · have h0 : u' 0 = u 0 := by simp [u']
        have h1 : u' 1 = u 1 := by simp [u']
        have h2 : u' 2 = ⟨(u 2).val + 1, hnext⟩ := by simp [u']
        rw [h0, h1, h2, show tent1D R (u 0) * tent1D R (u 1) * tent1D R ⟨(u 2).val + 1, hnext⟩ -
            tent1D R (u 0) * tent1D R (u 1) * tent1D R (u 2) =
            (tent1D R ⟨(u 2).val + 1, hnext⟩ - tent1D R (u 2)) * (tent1D R (u 0) * tent1D R (u 1)) by ring, abs_mul]
        exact (mul_le_mul hlip1 (hp1 (u 0) (u 1)) (abs_nonneg _) (by positivity)).trans (by linarith)
    have hn1 : ‖((tent3D R u' : ℝ) : ℂ) * (vE u' - vE u)‖ ≤ ‖vE u' - vE u‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right htu'_le1 (norm_nonneg _)).trans (one_mul _).le
    have hn2 : ‖(((tent3D R u' - tent3D R u : ℝ) : ℂ)) * (vE u - vbarE)‖ ≤ (1 / (R : ℝ)) * ‖vE u - vbarE‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hdtent (norm_nonneg _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add hn1 hn2)) 2
    have h2ab : (‖vE u' - vE u‖ + (1 / (R : ℝ)) * ‖vE u - vbarE‖) ^ 2 ≤
        2 * ‖vE u' - vE u‖ ^ 2 + (2 / (R : ℝ) ^ 2) * ‖vE u - vbarE‖ ^ 2 := by
      have hid : (‖vE u' - vE u‖ + (1 / (R : ℝ)) * ‖vE u - vbarE‖) ^ 2 +
          (‖vE u' - vE u‖ - (1 / (R : ℝ)) * ‖vE u - vbarE‖) ^ 2 =
          2 * ‖vE u' - vE u‖ ^ 2 + (2 / (R : ℝ) ^ 2) * ‖vE u - vbarE‖ ^ 2 := by ring
      linarith [sq_nonneg (‖vE u' - vE u‖ - (1 / (R : ℝ)) * ‖vE u - vbarE‖), hid]
    exact hsq.trans h2ab
  have hout_edge : ∀ (x : Torus3D L) (d : Fin 3),
      (¬ ∃ u : SweepCommit.Cube3D (6 * R), (u d).val + 1 < 6 * R ∧ embedCube6 L R x₀ u = x) →
      w (x + TrialUpdates.torusBasis L d) - w x = 0 := by
    intro x d hno
    have hwx0 : w x = 0 := by
      by_cases hx : ∃ u, embedCube6 L R x₀ u = x
      · rcases hx with ⟨u, rfl⟩
        have htop : (u d).val = 6 * R - 1 := by
          have := (u d).isLt; by_contra hne; exact hno ⟨u, by omega, rfl⟩
        rw [hw_emb u, htent_bdy u d (Or.inr htop)]; simp
      · exact hw_out x hx
    have hwx1 : w (x + TrialUpdates.torusBasis L d) = 0 := by
      by_cases hx1 : ∃ u', embedCube6 L R x₀ u' = x + TrialUpdates.torusBasis L d
      · rcases hx1 with ⟨u', hu'⟩
        have hzero : (u' d).val = 0 := by
          by_contra hne0
          let u : SweepCommit.Cube3D (6 * R) := Function.update u' d ⟨(u' d).val - 1, by omega⟩
          have hlt : (u d).val + 1 < 6 * R := by simp only [u, Function.update_self]; have := (u' d).isLt; omega
          have hemb : embedCube6 L R x₀ u = x := by
            have hstep : embedCube6 L R x₀ u + TrialUpdates.torusBasis L d = embedCube6 L R x₀ u' := by
              funext j; simp only [Pi.add_apply, embedCube6, TrialUpdates.torusBasis, u]
              by_cases hjd : j = d
              · subst hjd; simp only [ite_true, Function.update_self]
                have h1 : (((u' j).val - 1 : ℕ) : ZMod L) + 1 = ((u' j).val : ZMod L) := by
                  have hnat : ((u' j).val - 1) + 1 = (u' j).val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hne0)
                  simpa only [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast (R := ZMod L)) hnat
                rw [add_assoc, h1]
              · simp only [ite_eq_right hjd, Function.update_of_ne hjd, add_zero]
            exact add_right_cancel (hstep.trans hu')
          exact hno ⟨u, hlt, hemb⟩
        rw [← hu', hw_emb u', htent_bdy u' d (Or.inl hzero)]; simp
      · exact hw_out _ hx1
    rw [hwx1, hwx0, sub_zero]
  have hgrad_split : TrialUpdates.torusGradNormSq L w =
      ∑ d : Fin 3, ∑ u ∈ (Finset.univ : Finset (SweepCommit.Cube3D (6 * R))).filter (fun u => (u d).val + 1 < 6 * R),
        ‖w (embedCube6 L R x₀ u + TrialUpdates.torusBasis L d) - w (embedCube6 L R x₀ u)‖ ^ 2 := by
    unfold TrialUpdates.torusGradNormSq; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_image (f := fun x : Torus3D L => ‖w (x + TrialUpdates.torusBasis L d) - w x‖ ^ 2)
      (g := embedCube6 L R x₀) (fun _ _ _ _ h => hinj h)]
    exact (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by
      have hno : ¬ ∃ u : SweepCommit.Cube3D (6 * R), (u d).val + 1 < 6 * R ∧ embedCube6 L R x₀ u = x := by
        rintro ⟨u, hlt, rfl⟩
        exact hx (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
      rw [hout_edge x d hno, norm_zero, zero_pow two_ne_zero]).symm
  have hdir_le : ∀ d : Fin 3,
      ∑ u ∈ (Finset.univ : Finset (SweepCommit.Cube3D (6 * R))).filter (fun u => (u d).val + 1 < 6 * R),
        ‖w (embedCube6 L R x₀ u + TrialUpdates.torusBasis L d) - w (embedCube6 L R x₀ u)‖ ^ 2 ≤
      2 * (∑ u ∈ (Finset.univ : Finset (SweepCommit.Cube3D (6 * R))).filter (fun u => (u d).val + 1 < 6 * R),
          if h : (u d).val + 1 < 6 * R then ‖vE (Function.update u d ⟨(u d).val + 1, h⟩) - vE u‖ ^ 2 else 0) +
      (2 / (R : ℝ) ^ 2) * ∑ u : SweepCommit.Cube3D (6 * R), ‖vE u - vbarE‖ ^ 2 := fun d => by
    let S_d : Finset (SweepCommit.Cube3D (6 * R)) := Finset.univ.filter (fun u => (u d).val + 1 < 6 * R)
    calc ∑ u ∈ S_d, ‖w (embedCube6 L R x₀ u + TrialUpdates.torusBasis L d) - w (embedCube6 L R x₀ u)‖ ^ 2
        ≤ ∑ u ∈ S_d, (2 * (if h : (u d).val + 1 < 6 * R then ‖vE (Function.update u d ⟨(u d).val + 1, h⟩) - vE u‖ ^ 2 else 0) +
            (2 / (R : ℝ) ^ 2) * ‖vE u - vbarE‖ ^ 2) := Finset.sum_le_sum fun u hu => by
          have hlt := (Finset.mem_filter.mp hu).2; obtain ⟨hemb, hbd⟩ := hstep_coord u d hlt
          rw [hemb, dite_eq_left hlt]; exact hbd
      _ = 2 * (∑ u ∈ S_d, if h : (u d).val + 1 < 6 * R then ‖vE (Function.update u d ⟨(u d).val + 1, h⟩) - vE u‖ ^ 2 else 0) +
          (2 / (R : ℝ) ^ 2) * ∑ u ∈ S_d, ‖vE u - vbarE‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S_d) fun _ _ _ => sq_nonneg _) (by positivity))
  have hgrad_id : (∑ d : Fin 3,
      ∑ u ∈ (Finset.univ : Finset (SweepCommit.Cube3D (6 * R))).filter (fun u => (u d).val + 1 < 6 * R),
        if h : (u d).val + 1 < 6 * R then ‖vE (Function.update u d ⟨(u d).val + 1, h⟩) - vE u‖ ^ 2 else 0) =
      SweepCommit.cubeGradSq vE := by
    rw [Fin.sum_univ_three]; unfold SweepCommit.cubeGradSq SweepCommit.grad1D
    congr 1
    · congr 1
      · let S0 := (Finset.univ : Finset (SweepCommit.Cube3D (6 * R))).filter (fun u => (u 0).val + 1 < 6 * R)
        let e0 : {u // u ∈ S0} ≃ Fin (6 * R) × Fin (6 * R) × Fin (6 * R - 1) :=
          { toFun := fun u => (u.1 1, u.1 2, ⟨(u.1 0).val, by have := (Finset.mem_filter.mp u.2).2; omega⟩)
            invFun := fun p => ⟨![⟨p.2.2.val, by omega⟩, p.1, p.2.1],
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩⟩
            left_inv := fun u => Subtype.ext (funext fun d => by fin_cases d <;> simp)
            right_inv := fun p => by ext <;> simp }
        rw [← Finset.sum_coe_sort S0 (fun u => if h : (u 0).val + 1 < 6 * R then ‖vE (Function.update u 0 ⟨(u 0).val + 1, h⟩) - vE u‖ ^ 2 else 0)]
        rw [Fintype.sum_equiv e0 _
          (fun p : Fin (6 * R) × Fin (6 * R) × Fin (6 * R - 1) =>
            ‖vE ![⟨p.2.2.val + 1, by omega⟩, p.1, p.2.1] - vE ![⟨p.2.2.val, by omega⟩, p.1, p.2.1]‖ ^ 2)
          (fun u => by
            rw [dite_eq_left (Finset.mem_filter.mp u.2).2]; apply congrArg (fun z : ℂ => ‖z‖ ^ 2); congr 1
            · apply congrArg vE; funext j; fin_cases j <;> simp [e0]
            · apply congrArg vE; funext j; fin_cases j <;> simp [e0])]
        simp only [Fintype.sum_prod_type]
      · let S1 := (Finset.univ : Finset (SweepCommit.Cube3D (6 * R))).filter (fun u => (u 1).val + 1 < 6 * R)
        let e1 : {u // u ∈ S1} ≃ Fin (6 * R) × Fin (6 * R) × Fin (6 * R - 1) :=
          { toFun := fun u => (u.1 0, u.1 2, ⟨(u.1 1).val, by have := (Finset.mem_filter.mp u.2).2; omega⟩)
            invFun := fun p => ⟨![p.1, ⟨p.2.2.val, by omega⟩, p.2.1],
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩⟩
            left_inv := fun u => Subtype.ext (funext fun d => by fin_cases d <;> simp)
            right_inv := fun p => by ext <;> simp }
        rw [← Finset.sum_coe_sort S1 (fun u => if h : (u 1).val + 1 < 6 * R then ‖vE (Function.update u 1 ⟨(u 1).val + 1, h⟩) - vE u‖ ^ 2 else 0)]
        rw [Fintype.sum_equiv e1 _
          (fun p : Fin (6 * R) × Fin (6 * R) × Fin (6 * R - 1) =>
            ‖vE ![p.1, ⟨p.2.2.val + 1, by omega⟩, p.2.1] - vE ![p.1, ⟨p.2.2.val, by omega⟩, p.2.1]‖ ^ 2)
          (fun u => by
            rw [dite_eq_left (Finset.mem_filter.mp u.2).2]; apply congrArg (fun z : ℂ => ‖z‖ ^ 2); congr 1
            · apply congrArg vE; funext j; fin_cases j <;> simp [e1]
            · apply congrArg vE; funext j; fin_cases j <;> simp [e1])]
        simp only [Fintype.sum_prod_type]
    · let S2 := (Finset.univ : Finset (SweepCommit.Cube3D (6 * R))).filter (fun u => (u 2).val + 1 < 6 * R)
      let e2 : {u // u ∈ S2} ≃ Fin (6 * R) × Fin (6 * R) × Fin (6 * R - 1) :=
        { toFun := fun u => (u.1 0, u.1 1, ⟨(u.1 2).val, by have := (Finset.mem_filter.mp u.2).2; omega⟩)
          invFun := fun p => ⟨![p.1, p.2.1, ⟨p.2.2.val, by omega⟩],
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩⟩
          left_inv := fun u => Subtype.ext (funext fun d => by fin_cases d <;> simp)
          right_inv := fun p => by ext <;> simp }
      rw [← Finset.sum_coe_sort S2 (fun u => if h : (u 2).val + 1 < 6 * R then ‖vE (Function.update u 2 ⟨(u 2).val + 1, h⟩) - vE u‖ ^ 2 else 0)]
      rw [Fintype.sum_equiv e2 _
        (fun p : Fin (6 * R) × Fin (6 * R) × Fin (6 * R - 1) =>
          ‖vE ![p.1, p.2.1, ⟨p.2.2.val + 1, by omega⟩] - vE ![p.1, p.2.1, ⟨p.2.2.val, by omega⟩]‖ ^ 2)
        (fun u => by
          rw [dite_eq_left (Finset.mem_filter.mp u.2).2]; apply congrArg (fun z : ℂ => ‖z‖ ^ 2); congr 1
          · apply congrArg vE; funext j; fin_cases j <;> simp [e2]
          · apply congrArg vE; funext j; fin_cases j <;> simp [e2])]
      simp only [Fintype.sum_prod_type]
  have hpoinc := SweepCommit.cube_poincare_3d (R := 6 * R) (by omega) vE
  have hsum_dir := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => hdir_le d
  rw [← hgrad_split, Finset.sum_add_distrib, ← Finset.mul_sum, hgrad_id, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_dir
  have hpoinc_mul : (3 : ℝ) * ((2 / (R : ℝ) ^ 2) * ∑ u : SweepCommit.Cube3D (6 * R), ‖vE u - vbarE‖ ^ 2) ≤
      648 * SweepCommit.cubeGradSq vE := by
    have h1 := mul_le_mul_of_nonneg_left hpoinc (show 0 ≤ (3 : ℝ) * (2 / (R : ℝ) ^ 2) by positivity)
    have hrew : (3 : ℝ) * (2 / (R : ℝ) ^ 2) * (3 * ((6 * R : ℕ) : ℝ) ^ 2 * SweepCommit.cubeGradSq vE) =
        648 * SweepCommit.cubeGradSq vE := by push_cast; field_simp [hRpos.ne']; ring
    linarith
  linarith

/-- **Local-Gradient Cube-Weight Sobolev Inequality**:
For ANY embedded cube `E = embedCube6 L R x₀ (Cube3D (6 R))` (`1 ≤ R`, `6 R < L`), ANY subcube
`Q_sub ⊆ {u | ∀ d, R ≤ u d < 5 R}` (`Q_sub.Nonempty`), ANY nonnegative weights `0 ≤ m u ≤ M`
with `∑_{u ∈ Q_sub} m u ≤ N`, and ANY lattice function `v : Torus3D L → ℂ` with mean `v_Q` on
`Q_sub`, proves:
`∑_{u ∈ Q_sub} m u * ‖v (embedCube6 L R x₀ u) - v_Q‖² ≤ 26000 * M^{1/3} * N^{2/3} * cubeGradSq (v ∘ embedCube6)`! -/
theorem cube_weighted_sobolev_eq3 {L R : ℕ} [NeZero L] (hR : 1 ≤ R) (hL : 6 * R < L)
    (x₀ : Torus3D L) (v : Torus3D L → ℂ)
    (Q_sub : Finset (SweepCommit.Cube3D (6 * R))) (hQ_ne : Q_sub.Nonempty)
    (hQ_inner : ∀ u ∈ Q_sub, ∀ d : Fin 3, R ≤ (u d).val ∧ (u d).val < 5 * R)
    (m : SweepCommit.Cube3D (6 * R) → ℝ) {M N : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hm_nn : ∀ u ∈ Q_sub, 0 ≤ m u) (hm_ub : ∀ u ∈ Q_sub, m u ≤ M)
    (hm_sum : ∑ u ∈ Q_sub, m u ≤ N) :
    let vE : SweepCommit.Cube3D (6 * R) → ℂ := fun u => v (embedCube6 L R x₀ u)
    let vQ : ℂ := (((Q_sub.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ u ∈ Q_sub, vE u
    ∑ u ∈ Q_sub, m u * ‖vE u - vQ‖ ^ 2 ≤
      26000 * M ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ) * SweepCommit.cubeGradSq vE := by
  intro vE vQ
  have hinj := embedCube6_injective hL x₀
  let vbarE : ℂ := SweepCommit.cubeMean vE
  let w : Torus3D L → ℂ := tentCutoffFn x₀ vE
  have hw_emb := tentCutoffFn_emb hL x₀ vE
  have hw_grad : TrialUpdates.torusGradNormSq L w ≤ 650 * SweepCommit.cubeGradSq vE :=
    tent_cutoff_grad_le hR hL x₀ vE
  let c_w : ℂ := ((Fintype.card (Torus3D L) : ℝ) : ℂ)⁻¹ * ∑ x : Torus3D L, w x
  let w₀ : Torus3D L → ℂ := fun x => w x - c_w
  have hw₀_zero : ∑ x : Torus3D L, w₀ x = 0 := by
    simp only [w₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c_w]
    have hne : ((Fintype.card (Torus3D L) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (by simp [Torus3D, ZMod.card, NeZero.ne L]))
    have : (Fintype.card (Torus3D L) : ℂ) * (((Fintype.card (Torus3D L) : ℝ) : ℂ)⁻¹ * ∑ x : Torus3D L, w x) =
        ∑ x : Torus3D L, w x := by push_cast; field_simp [hne]
    linear_combination -this
  have hw₀_grad : TrialUpdates.torusGradNormSq L w₀ = TrialUpdates.torusGradNormSq L w := by
    unfold TrialUpdates.torusGradNormSq
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [w₀]
  set S : ℝ := ∑ u ∈ Q_sub, m u * ‖vE u - vQ‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun u hu => mul_nonneg (hm_nn u hu) (sq_nonneg _)
  have hgrad_nn : 0 ≤ SweepCommit.cubeGradSq vE := by
    unfold SweepCommit.cubeGradSq SweepCommit.grad1D
    refine add_nonneg (add_nonneg ?_ ?_) ?_ <;>
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hS0 : S = 0
  · rw [hS0]; positivity
  have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
  let h_loc : SweepCommit.Cube3D (6 * R) → ℂ := fun u => (m u : ℂ) * (vE u - vQ)
  let h_avg : ℂ := (((Q_sub.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ u ∈ Q_sub, h_loc u
  let g_loc : SweepCommit.Cube3D (6 * R) → ℂ := fun u => h_loc u - h_avg
  let g : Torus3D L → ℂ := fun x =>
    if h : ∃ u ∈ Q_sub, embedCube6 L R x₀ u = x then g_loc (Classical.choose h) else 0
  have hg_emb : ∀ u ∈ Q_sub, g (embedCube6 L R x₀ u) = g_loc u := fun u hu => by
    dsimp only [g]
    have hex : ∃ u' ∈ Q_sub, embedCube6 L R x₀ u' = embedCube6 L R x₀ u := ⟨u, hu, rfl⟩
    rw [dite_eq_left hex, hinj (Classical.choose_spec hex).2]
  have hg_zero_out : ∀ x ∉ Q_sub.image (embedCube6 L R x₀), g x = 0 := fun x hx => by
    dsimp only [g]; rw [dite_eq_right (fun ⟨u, hu, heq⟩ => hx (Finset.mem_image.mpr ⟨u, hu, heq⟩))]
  have hcardQ_pos : (0 : ℝ) < (Q_sub.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hQ_ne)
  have hsum_vQ : ∑ u ∈ Q_sub, (vE u - vQ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; dsimp only [vQ]
    rw [← Complex.ofReal_natCast, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hcardQ_pos.ne',
      Complex.ofReal_one, one_mul, sub_self]
  have hsum_gloc : ∑ u ∈ Q_sub, g_loc u = 0 := by
    simp only [g_loc, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, h_avg]
    rw [← Complex.ofReal_natCast, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hcardQ_pos.ne',
      Complex.ofReal_one, one_mul, sub_self]
  have hpair_eq : Traces.cInner g w₀ = (S : ℂ) := by
    unfold Traces.cInner
    rw [← Finset.sum_subset (Finset.subset_univ (Q_sub.image (embedCube6 L R x₀)))
      (fun x _ hx => by rw [hg_zero_out x hx, star_zero, zero_mul]),
      Finset.sum_image (fun _ _ _ _ h => hinj h)]
    have hterm : ∀ u ∈ Q_sub, star (g (embedCube6 L R x₀ u)) * w₀ (embedCube6 L R x₀ u) =
        star (g_loc u) * (vE u - vQ) + star (g_loc u) * (vQ - vbarE - c_w) := fun u hu => by
      rw [hg_emb u hu]; dsimp only [w₀, w, vbarE]; rw [hw_emb u]
      have h1 : tent3D R u = 1 := by
        unfold tent3D
        rw [tent1D_eq_one hR (hQ_inner u hu 0).1 (hQ_inner u hu 0).2,
          tent1D_eq_one hR (hQ_inner u hu 1).1 (hQ_inner u hu 1).2,
          tent1D_eq_one hR (hQ_inner u hu 2).1 (hQ_inner u hu 2).2]; norm_num
      rw [h1, Complex.ofReal_one, one_mul]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← star_sum, hsum_gloc,
      star_zero, zero_mul, add_zero]
    have hsplit_g : ∀ u ∈ Q_sub, star (g_loc u) * (vE u - vQ) =
        ((m u * ‖vE u - vQ‖ ^ 2 : ℝ) : ℂ) - star h_avg * (vE u - vQ) := fun u _ => by
      have h1 : star (g_loc u) * (vE u - vQ) =
          (m u : ℂ) * ((vE u - vQ) * starRingEnd ℂ (vE u - vQ)) - star h_avg * (vE u - vQ) := by
        simp only [g_loc, h_loc, star_sub, star_mul, RCLike.star_def, Complex.conj_ofReal, map_sub]; ring
      rw [h1, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
    rw [Finset.sum_congr rfl hsplit_g, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_vQ, mul_zero,
      sub_zero, Complex.ofReal_sum]
  have hg_l1 : TrialUpdates.vecL1Norm g ≤ 2 * Real.sqrt (N * S) := by
    unfold TrialUpdates.vecL1Norm
    rw [← Finset.sum_subset (Finset.subset_univ (Q_sub.image (embedCube6 L R x₀)))
      (fun x _ hx => by rw [hg_zero_out x hx, norm_zero]),
      Finset.sum_image (fun _ _ _ _ h => hinj h)]
    have hsum_h : ∑ u ∈ Q_sub, ‖h_loc u‖ ≤ Real.sqrt (N * S) := by
      have hcs := Traces.real_sum_mul_sq_le Q_sub (fun u => Real.sqrt (m u)) (fun u => Real.sqrt (m u) * ‖vE u - vQ‖)
      have h1 : ∑ u ∈ Q_sub, ‖h_loc u‖ = ∑ u ∈ Q_sub, Real.sqrt (m u) * (Real.sqrt (m u) * ‖vE u - vQ‖) :=
        Finset.sum_congr rfl fun u hu => by
          dsimp only [h_loc]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hm_nn u hu),
            ← mul_assoc, Real.mul_self_sqrt (hm_nn u hu)]
      have hs1 : ∑ u ∈ Q_sub, (Real.sqrt (m u)) ^ 2 = ∑ u ∈ Q_sub, m u :=
        Finset.sum_congr rfl fun u hu => Real.sq_sqrt (hm_nn u hu)
      have hs2 : ∑ u ∈ Q_sub, (Real.sqrt (m u) * ‖vE u - vQ‖) ^ 2 = S :=
        Finset.sum_congr rfl fun u hu => by rw [mul_pow, Real.sq_sqrt (hm_nn u hu)]
      rw [hs1, hs2] at hcs; rw [h1]
      exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_right hm_sum hS_nn))
    have havg_bd : (Q_sub.card : ℝ) * ‖h_avg‖ ≤ ∑ u ∈ Q_sub, ‖h_loc u‖ := by
      dsimp only [h_avg]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcardQ_pos),
        ← mul_assoc, mul_inv_cancel₀ hcardQ_pos.ne', one_mul]
      exact norm_sum_le Q_sub h_loc
    calc ∑ u ∈ Q_sub, ‖g (embedCube6 L R x₀ u)‖
        = ∑ u ∈ Q_sub, ‖h_loc u - h_avg‖ := Finset.sum_congr rfl fun u hu => by rw [hg_emb u hu]
      _ ≤ ∑ u ∈ Q_sub, (‖h_loc u‖ + ‖h_avg‖) := Finset.sum_le_sum fun _ _ => norm_sub_le _ _
      _ = (∑ u ∈ Q_sub, ‖h_loc u‖) + (Q_sub.card : ℝ) * ‖h_avg‖ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * Real.sqrt (N * S) := by linarith
  have hg_l2 : Traces.vecNorm g ≤ Real.sqrt (M * S) := by
    unfold Traces.vecNorm; refine Real.sqrt_le_sqrt ?_
    unfold Traces.vecNormSq
    rw [← Finset.sum_subset (Finset.subset_univ (Q_sub.image (embedCube6 L R x₀)))
      (fun x _ hx => by rw [hg_zero_out x hx, norm_zero, zero_pow two_ne_zero]),
      Finset.sum_image (fun _ _ _ _ h => hinj h)]
    have hvar_le : ∑ u ∈ Q_sub, ‖h_loc u - h_avg‖ ^ 2 ≤ ∑ u ∈ Q_sub, ‖h_loc u‖ ^ 2 := by
      have hexp : ∀ u ∈ Q_sub, ‖h_loc u - h_avg‖ ^ 2 =
          ‖h_loc u‖ ^ 2 - 2 * (star h_avg * h_loc u).re + ‖h_avg‖ ^ 2 := fun u _ => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
        have hre : (h_loc u * starRingEnd ℂ h_avg).re = (star h_avg * h_loc u).re := by
          rw [← Complex.conj_re (h_loc u * starRingEnd ℂ h_avg)]; simp [RCLike.star_def, mul_comm]
        linarith
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
      have hre_sum : ∑ u ∈ Q_sub, (star h_avg * h_loc u).re = (Q_sub.card : ℝ) * ‖h_avg‖ ^ 2 := by
        rw [← Complex.re_sum, ← Finset.mul_sum]
        have hsum_h : ∑ u ∈ Q_sub, h_loc u = ((Q_sub.card : ℝ) : ℂ) * h_avg := by
          dsimp only [h_avg]; rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hcardQ_pos.ne',
            Complex.ofReal_one, one_mul]
        rw [hsum_h, show star h_avg * (((Q_sub.card : ℝ) : ℂ) * h_avg) =
            ((Q_sub.card : ℝ) : ℂ) * (h_avg * starRingEnd ℂ h_avg) by simp [RCLike.star_def]; ring,
          Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hre_sum]; nlinarith [mul_nonneg hcardQ_pos.le (sq_nonneg ‖h_avg‖)]
    have h2 : ∑ u ∈ Q_sub, ‖h_loc u‖ ^ 2 ≤ M * S := by
      dsimp only [S]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      dsimp only [h_loc]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hm_nn u hu), mul_pow,
        show m u ^ 2 * ‖vE u - vQ‖ ^ 2 = m u * (m u * ‖vE u - vQ‖ ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right (hm_ub u hu) (mul_nonneg (hm_nn u hu) (sq_nonneg _))
    calc ∑ u ∈ Q_sub, ‖g (embedCube6 L R x₀ u)‖ ^ 2
        = ∑ u ∈ Q_sub, ‖h_loc u - h_avg‖ ^ 2 := Finset.sum_congr rfl fun u hu => by rw [hg_emb u hu]
      _ ≤ M * S := hvar_le.trans h2
  have hpair := (TrialUpdates.torus_meanZero_pairing_and_sup_le w₀ hw₀_zero).1 g
  rw [hpair_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS_pos, hw₀_grad] at hpair
  have hmain : S ≤ 2 * Real.sqrt (650 * SweepCommit.cubeGradSq vE) *
      (Real.sqrt (M * S)) ^ (1 / 3 : ℝ) * (2 * Real.sqrt (N * S)) ^ (2 / 3 : ℝ) :=
    hpair.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw_grad) zero_le_two)
      (Real.rpow_le_rpow (Traces.vecNorm_nonneg g) hg_l2 (by norm_num)) (Real.rpow_nonneg (Traces.vecNorm_nonneg g) _) (by positivity))
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => norm_nonneg _) hg_l1 (by norm_num))
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) _) (by positivity))
  have hsq : S ^ 2 ≤ (26000 * M ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ) * SweepCommit.cubeGradSq vE) * S := by
    have hsq1 := pow_le_pow_left₀ hS_pos.le hmain 2
    have h2pow : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 2 ≤ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      calc (2 : ℝ) ^ ((2 / 3 : ℝ) * (2 : ℕ)) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
        _ = 4 := by norm_num
    have hr1 : ((Real.sqrt (M * S)) ^ (1 / 3 : ℝ)) ^ 2 = M ^ (1 / 3 : ℝ) * S ^ (1 / 3 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg hM hS_nn), ← Real.rpow_natCast,
        ← Real.rpow_mul (mul_nonneg hM hS_nn), Real.mul_rpow hM hS_nn]; norm_num
    have hr2 : ((2 * Real.sqrt (N * S)) ^ (2 / 3 : ℝ)) ^ 2 =
        ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 2 * (N ^ (2 / 3 : ℝ) * S ^ (2 / 3 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), mul_pow]; congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg hN hS_nn), ← Real.rpow_natCast,
        ← Real.rpow_mul (mul_nonneg hN hS_nn), Real.mul_rpow hN hS_nn]; norm_num
    have hS1 : S ^ (1 / 3 : ℝ) * S ^ (2 / 3 : ℝ) = S := by rw [← Real.rpow_add hS_pos]; norm_num
    calc S ^ 2 ≤ (2 * Real.sqrt (650 * SweepCommit.cubeGradSq vE)) ^ 2 *
            ((Real.sqrt (M * S)) ^ (1 / 3 : ℝ)) ^ 2 * ((2 * Real.sqrt (N * S)) ^ (2 / 3 : ℝ)) ^ 2 := by
          simpa [mul_pow] using hsq1
      _ = (4 * (650 * SweepCommit.cubeGradSq vE)) * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 2 *
            (M ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ)) * (S ^ (1 / 3 : ℝ) * S ^ (2 / 3 : ℝ)) := by
          rw [mul_pow, Real.sq_sqrt (by positivity), hr1, hr2]; ring
      _ ≤ (4 * (650 * SweepCommit.cubeGradSq vE)) * 4 * (M ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ)) * S := by
          rw [hS1]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2pow (by positivity)) (by positivity)) hS_nn
      _ ≤ (26000 * M ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ) * SweepCommit.cubeGradSq vE) * S := by
          have hnn : 0 ≤ M ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ) * SweepCommit.cubeGradSq vE * S := by positivity
          linarith
  nlinarith

/-- Exact algebraic cancellation identity on `GlobalStageState`:
`st.activeDirichlet f = (1 / 2) ∑_{i, j} Im(r_i) Im(r_j) ‖√t G_{ij}‖² ‖f_i - f_j‖²`. -/
lemma activeDirichlet_eq_dirichletFormC {L : ℕ} [NeZero L] (st : GlobalStageState L)
    (ht : 0 < st.t) (hA : ∀ i ∈ st.activeSet, st.siteA i ≠ 0)
    (f : {i // i ∈ st.activeSet} → ℂ) :
    let p : {i // i ∈ st.activeSet} → ℝ := fun i => (st.site i.1).rExact.im
    let h : Matrix {i // i ∈ st.activeSet} {i // i ∈ st.activeSet} ℂ :=
      fun i j => (Real.sqrt st.t : ℂ) * st.fullRes i.1 j.1
    st.activeDirichlet f =
      SweepCommit.dirichletFormC (fun i j => p i * p j * ‖h i j‖ ^ 2) f := by
  intro p h
  unfold GlobalStageState.activeDirichlet TrialUpdates.portDirichlet SweepCommit.dirichletFormC
  congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · have hAi : ‖st.siteA i.1‖ ≠ 0 := (norm_pos_iff.mpr (hA i.1 i.2)).ne'
    have hAj : ‖st.siteA j.1‖ ≠ 0 := (norm_pos_iff.mpr (hA j.1 j.2)).ne'
    simp only [GlobalStageState.siteP, TrialUpdates.pSite, GlobalStageState.activeF,
      GlobalStageState.activeK, hij, ↓reduceIte, p, h, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt ht.le]
    field_simp [hAi, hAj]

/-- **Simultaneous Multi-Block Real Comparison Form `(A)` Preservation**:
Compares the post-commit Dirichlet energy `D_1 = st_comm.activeDirichlet` simultaneously against
the single Schur trace `D_tr` of `st_pre.activeDirichlet` via `SweepCommit.simultaneous_real_form_comparison`,
`SweepCommit.dualForm_traceFormC_eq_zeroPad`, and `SweepCommit.dualForm_comparison_of_primal`,
propagating BOTH broad and sharp Comparison Form `(A)` to `st_comm` with relative error `ε_comm`! -/
theorem commit_simultaneous_real_form_comparison_A (P : ScaleParams) (H : HorizonConfig P)
    (η : Torus3D H.L → Bool) (st_pre : GlobalStageState H.L)
    (hleg : LegalStageBoundary P H η st_pre)
    (V_del failPending : Finset (Torus3D H.L))
    {D_pre1 C_s_pre1 C_b C_tr ε₃ ε₄ : ℝ}
    (hCb : 0 ≤ C_b) (hε₃ : 0 ≤ ε₃) (hε₄ : 0 ≤ ε₄)
    (hD_pre1 : ∀ z : {i // i ∈ st_pre.activeSet} → ℂ, (∑ i, z i = 0) →
      st_pre.activeInvForm z ≤
        D_pre1 * (∑ i : {i // i ∈ st_pre.activeSet}, (st_pre.siteP i.1)⁻¹ ^ 2 * ‖z i‖ ^ 2) +
        C_s_pre1 * st_pre.t * TrialUpdates.torusInvLap H.L (st_pre.zeroPadActive z))
    (hprimal_hyp :
      let st_comm := applySimultaneousCommit st_pre P.σ η V_del failPending
      let R_sub : Finset {x // x ∈ st_pre.activeSet} := Finset.univ.filter (fun i => i.1 ∈ st_comm.activeSet)
      let p : {x // x ∈ st_pre.activeSet} → ℝ := fun i => (st_pre.site i.1).rExact.im
      let h₀ : Matrix {x // x ∈ st_pre.activeSet} {x // x ∈ st_pre.activeSet} ℂ :=
        fun i j => (Real.sqrt st_pre.t : ℂ) * st_pre.fullRes i.1 j.1
      let h₁ : Matrix {x // x ∈ st_pre.activeSet} {x // x ∈ st_pre.activeSet} ℂ :=
        fun i j => (Real.sqrt st_pre.t : ℂ) * st_comm.fullRes i.1 j.1
      ∀ f : {x // x ∈ st_pre.activeSet} → ℂ,
        ∃ (delMean : {x // x ∈ st_pre.activeSet} → ℂ) (E_b : ℝ),
          0 ≤ E_b ∧
          SweepCommit.survFormC R_sub (fun i j => p i * p j * ‖h₁ i j - h₀ i j‖ ^ 2) f ≤ ε₃ * E_b ∧
          SweepCommit.incidentFormC R_sub (fun i j => p i * p j * ‖h₀ i j‖ ^ 2)
            (SweepCommit.gridCubeMeanExtension R_sub delMean f) ≤ ε₄ * E_b ∧
          SweepCommit.traceFormC R_sub (fun i j => p i * p j * ‖h₀ i j‖ ^ 2) f ≤ C_b * E_b ∧
          E_b ≤ C_tr * SweepCommit.traceFormC R_sub (fun i j => p i * p j * ‖h₀ i j‖ ^ 2) f)
    (hε_lt1 : (2 * Real.sqrt (ε₃ * C_b) + ε₃ + ε₄) * C_tr < 1)
    (hCtr : 0 ≤ C_tr) :
    let st_comm := applySimultaneousCommit st_pre P.σ η V_del failPending
    let ε_comm : ℝ := (2 * Real.sqrt (ε₃ * C_b) + ε₃ + ε₄) * C_tr
    ∀ z : {i // i ∈ st_comm.activeSet} → ℂ, (∑ i, z i = 0) →
      (1 + ε_comm)⁻¹ * P.c_broad *
          (Traces.vecNormSq z + st_comm.t0 * st_comm.t * TrialUpdates.torusInvLap H.L (st_comm.zeroPadActive z)) ≤
        st_comm.activeInvForm z ∧
      st_comm.activeInvForm z ≤
        (1 - ε_comm)⁻¹ * P.C_broad *
          (Traces.vecNormSq z + st_comm.t0 * st_comm.t * TrialUpdates.torusInvLap H.L (st_comm.zeroPadActive z)) ∧
      st_comm.activeInvForm z ≤
        (1 - ε_comm)⁻¹ * D_pre1 *
          (∑ i : {i // i ∈ st_comm.activeSet}, (st_comm.siteP i.1)⁻¹ ^ 2 * ‖z i‖ ^ 2) +
        (1 - ε_comm)⁻¹ * C_s_pre1 * st_comm.t * TrialUpdates.torusInvLap H.L (st_comm.zeroPadActive z) := by
  intro st_comm ε_comm z hneut
  have ht0 : 0 < st_pre.t := hleg.t_eq ▸ H.clock_pos st_pre.stage
  have ht0_nn : 0 ≤ st_pre.t0 := hleg.t0_eq ▸ (H.clock_pos 0).le
  have hsurv_sub : st_comm.activeSet ⊆ st_pre.activeSet := by
    rw [applySimultaneousCommit_activeSet]; exact Finset.sdiff_subset
  let R_sub : Finset {x // x ∈ st_pre.activeSet} := Finset.univ.filter (fun i => i.1 ∈ st_comm.activeSet)
  let p : {x // x ∈ st_pre.activeSet} → ℝ := fun i => (st_pre.site i.1).rExact.im
  let h₀ : Matrix {x // x ∈ st_pre.activeSet} {x // x ∈ st_pre.activeSet} ℂ :=
    fun i j => (Real.sqrt st_pre.t : ℂ) * st_pre.fullRes i.1 j.1
  let h₁ : Matrix {x // x ∈ st_pre.activeSet} {x // x ∈ st_pre.activeSet} ℂ :=
    fun i j => (Real.sqrt st_pre.t : ℂ) * st_comm.fullRes i.1 j.1
  let w₀ : {x // x ∈ st_pre.activeSet} → {x // x ∈ st_pre.activeSet} → ℝ :=
    fun i j => p i * p j * ‖h₀ i j‖ ^ 2
  let w₁ : {x // x ∈ st_pre.activeSet} → {x // x ∈ st_pre.activeSet} → ℝ :=
    fun i j => p i * p j * ‖h₁ i j‖ ^ 2
  have hp_nn : ∀ i, 0 ≤ p i := fun i => le_trans P.hcr_pos.le (hleg.r_bounds i.1 i.2).1
  have hw₀_nn : ∀ i j, 0 ≤ w₀ i j := fun i j => mul_nonneg (mul_nonneg (hp_nn i) (hp_nn j)) (sq_nonneg _)
  have hA_ne : ∀ i ∈ st_pre.activeSet, st_pre.siteA i ≠ 0 := fun i hi =>
    norm_pos_iff.mp (lt_of_lt_of_le P.hcA_pos (hleg.A_bounds i hi).1)
  have hA_ne' : ∀ i ∈ st_comm.activeSet, st_comm.siteA i ≠ 0 := fun i hi => by
    rw [applySimultaneousCommit_siteA_surv st_pre P.σ η V_del failPending hi]
    exact hA_ne i (hsurv_sub hi)
  have hε_nn : 0 ≤ ε_comm := mul_nonneg (by linarith [Real.sqrt_nonneg (ε₃ * C_b)]) hCtr
  -- Primal comparison for all `f : {x // x ∈ st_pre.activeSet} → ℂ`
  have hprimal : ∀ f : {x // x ∈ st_pre.activeSet} → ℂ,
      (1 - ε_comm) * SweepCommit.traceFormC R_sub w₀ f ≤ SweepCommit.survFormC R_sub w₁ f ∧
      SweepCommit.survFormC R_sub w₁ f ≤ (1 + ε_comm) * SweepCommit.traceFormC R_sub w₀ f := by
    intro f
    rcases hprimal_hyp f with ⟨delMean, E_b, hEb, heq3, heq4, hb_hi, hb_lo⟩
    have hcomp := (SweepCommit.simultaneous_real_form_comparison R_sub p hp_nn h₀ h₁ delMean f
      hEb hε₃ hε₄ hCb heq3 heq4 hb_hi hb_lo).2
    have habs := abs_le.mp hcomp
    exact ⟨by linarith, by linarith⟩
  -- Embed neutral charge `z` onto `st_pre.activeSet` by zero-padding outside `R_sub`
  let zA : {x // x ∈ st_pre.activeSet} → ℂ := fun i => if hi : i.1 ∈ st_comm.activeSet then z ⟨i.1, hi⟩ else 0
  have hzA_pad : SweepCommit.zeroPad R_sub zA = zA := funext fun i => by
    unfold SweepCommit.zeroPad R_sub zA
    by_cases hi : i.1 ∈ st_comm.activeSet <;> simp [hi]
  have hzA_neut : ∑ i : {x // x ∈ st_pre.activeSet}, zA i = 0 := by
    rw [← hneut]
    let f : Torus3D H.L → ℂ := fun x => if hx : x ∈ st_comm.activeSet then z ⟨x, hx⟩ else 0
    have h1 : ∑ i : {x // x ∈ st_pre.activeSet}, zA i = ∑ x ∈ st_pre.activeSet, f x :=
      Finset.sum_coe_sort st_pre.activeSet f
    have h2 : ∑ i : {x // x ∈ st_comm.activeSet}, z i = ∑ x ∈ st_comm.activeSet, f x := by
      rw [← Finset.sum_coe_sort st_comm.activeSet f]
      exact Finset.sum_congr rfl fun i _ => by simp [f, i.2]
    rw [h1, h2]; exact (Finset.sum_subset hsurv_sub fun x _ hx => by simp [f, hx]).symm
  have hDir0_eq : ∀ g : {x // x ∈ st_pre.activeSet} → ℂ,
      st_pre.activeDirichlet g = SweepCommit.dirichletFormC w₀ g := fun g =>
    activeDirichlet_eq_dirichletFormC st_pre ht0 hA_ne g
  have hDir1_eq : ∀ f : {x // x ∈ st_pre.activeSet} → ℂ,
      SweepCommit.survFormC R_sub w₁ f =
        st_comm.activeDirichlet (fun i => f ⟨i.1, hsurv_sub i.2⟩) := fun f => by
    rw [activeDirichlet_eq_dirichletFormC st_comm ht0 hA_ne']
    unfold SweepCommit.survFormC SweepCommit.dirichletFormC
    congr 1
    let eR : {x // x ∈ st_comm.activeSet} ≃ {i : {x // x ∈ st_pre.activeSet} // i ∈ R_sub} :=
      { toFun := fun i => ⟨⟨i.1, hsurv_sub i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
        invFun := fun i => ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Finset.sum_coe_sort R_sub (fun i => ∑ j ∈ R_sub, w₁ i j * ‖f i - f j‖ ^ 2)]
    refine (Fintype.sum_equiv eR _ _ fun i => ?_).symm
    rw [← Finset.sum_coe_sort R_sub (fun j => w₁ (eR i).1 j * ‖f (eR i).1 - f j‖ ^ 2)]
    refine Fintype.sum_equiv eR _ _ fun j => ?_
    have hri := (applySimultaneousCommit_site_surv st_pre P.σ η V_del failPending i.2).2.2.2.2.2.1
    have hrj := (applySimultaneousCommit_site_surv st_pre P.σ η V_del failPending j.2).2.2.2.2.2.1
    dsimp only [eR, w₁, p, h₁]; rw [hri, hrj]; rfl
  have hX1_eq : st_comm.activeInvForm z = SweepCommit.dualForm (SweepCommit.survFormC R_sub w₁) zA := by
    unfold GlobalStageState.activeInvForm SweepCommit.dualForm; congr 1; ext y; constructor
    · rintro ⟨f, rfl⟩
      let fA : {x // x ∈ st_pre.activeSet} → ℂ := fun i => if hi : i.1 ∈ st_comm.activeSet then f ⟨i.1, hi⟩ else 0
      refine ⟨fA, ?_⟩
      have hres : (fun i : {x // x ∈ st_comm.activeSet} => fA ⟨i.1, hsurv_sub i.2⟩) = f :=
        funext fun i => by simp [fA, i.2]
      rw [hDir1_eq fA, hres]
      have hin : Traces.cInner z f = Traces.cInner zA fA := by
        unfold Traces.cInner
        let g : Torus3D H.L → ℂ := fun x => if hx : x ∈ st_comm.activeSet then star (z ⟨x, hx⟩) * f ⟨x, hx⟩ else 0
        have h1 : ∑ i : {x // x ∈ st_comm.activeSet}, star (z i) * f i = ∑ x ∈ st_comm.activeSet, g x := by
          rw [← Finset.sum_coe_sort st_comm.activeSet g]; exact Finset.sum_congr rfl fun i _ => by simp [g, i.2]
        have h2 : ∑ i : {x // x ∈ st_pre.activeSet}, star (zA i) * fA i = ∑ x ∈ st_pre.activeSet, g x := by
          rw [← Finset.sum_coe_sort st_pre.activeSet g]
          exact Finset.sum_congr rfl fun i _ => by dsimp only [zA, fA, g]; split_ifs <;> simp
        rw [h1, h2]; exact Finset.sum_subset hsurv_sub fun x _ hx => by simp [g, hx]
      rw [hin]
    · rintro ⟨fA, rfl⟩
      refine ⟨fun i => fA ⟨i.1, hsurv_sub i.2⟩, ?_⟩
      rw [hDir1_eq fA]
      have hin : Traces.cInner zA fA = Traces.cInner z (fun i => fA ⟨i.1, hsurv_sub i.2⟩) := by
        unfold Traces.cInner
        let g : Torus3D H.L → ℂ := fun x =>
          if hx : x ∈ st_comm.activeSet then star (z ⟨x, hx⟩) * fA ⟨x, hsurv_sub hx⟩ else 0
        have h1 : ∑ i : {x // x ∈ st_pre.activeSet}, star (zA i) * fA i = ∑ x ∈ st_pre.activeSet, g x := by
          rw [← Finset.sum_coe_sort st_pre.activeSet g]
          exact Finset.sum_congr rfl fun i _ => by dsimp only [zA, g]; split_ifs <;> simp
        have h2 : ∑ i : {x // x ∈ st_comm.activeSet}, star (z i) * fA ⟨i.1, hsurv_sub i.2⟩ =
            ∑ x ∈ st_comm.activeSet, g x := by
          rw [← Finset.sum_coe_sort st_comm.activeSet g]; exact Finset.sum_congr rfl fun i _ => by simp [g, i.2]
        rw [h1, h2]; exact (Finset.sum_subset hsurv_sub fun x _ hx => by simp [g, hx]).symm
      rw [hin]
  have hlap_nn : ∀ u : {x // x ∈ st_pre.activeSet} → ℂ, 0 ≤ TrialUpdates.torusInvLap H.L (st_pre.zeroPadActive u) := fun u => by
    unfold TrialUpdates.torusInvLap
    exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hbdd0 : BddAbove { y : ℝ | ∃ g : {x // x ∈ st_pre.activeSet} → ℂ,
      y = 2 * (Traces.cInner zA g).re - SweepCommit.dirichletFormC w₀ g } := by
    have hD_eq : SweepCommit.dirichletFormC w₀ = st_pre.activeDirichlet := funext fun g => (hDir0_eq g).symm
    rw [hD_eq]
    exact dualForm_bddAbove_of_lower_bound st_pre.activeDirichlet P.hcbroad_pos
      (fun g => by rw [← hD_eq]; exact SweepCommit.dirichletFormC_nonneg hw₀_nn g)
      (fun u hu => (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg ht0_nn ht0.le) (hlap_nn u))) P.hcbroad_pos.le).trans (hleg.form_broad u hu).1)
      zA hzA_neut
  have htr_eq : SweepCommit.dualForm (SweepCommit.traceFormC R_sub w₀) zA = st_pre.activeInvForm zA := by
    have h1 := SweepCommit.dualForm_traceFormC_eq_zeroPad R_sub hw₀_nn zA (by rwa [hzA_pad])
    rw [hzA_pad] at h1; rw [h1]
    unfold GlobalStageState.activeInvForm; congr 1; exact funext fun g => (hDir0_eq g).symm
  have hbdd_tr : BddAbove { y : ℝ | ∃ f : {x // x ∈ st_pre.activeSet} → ℂ,
      y = 2 * (Traces.cInner zA f).re - SweepCommit.traceFormC R_sub w₀ f } := by
    rcases hbdd0 with ⟨M, hM⟩
    refine ⟨M, fun _ ⟨f, hy⟩ => ?_⟩
    rw [hy]
    have hle : 2 * (Traces.cInner zA f).re - M ≤ SweepCommit.traceFormC R_sub w₀ f := by
      unfold SweepCommit.traceFormC
      refine le_csInf ⟨SweepCommit.dirichletFormC w₀ f, f, fun _ _ => rfl, rfl⟩ ?_
      rintro _ ⟨g, hgf, rfl⟩
      have hin : Traces.cInner zA g = Traces.cInner zA f :=
        Finset.sum_congr rfl fun i _ => by
          dsimp only [zA]; by_cases hi : i.1 ∈ st_comm.activeSet
          · rw [dite_eq_left hi, hgf i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)]
          · simp [hi]
      have hMg := hM ⟨g, rfl⟩; rw [hin] at hMg; linarith
    linarith
  have hdual_comp := SweepCommit.dualForm_comparison_of_primal
    (SweepCommit.survFormC R_sub w₁) (SweepCommit.traceFormC R_sub w₀) zA
    hε_nn hε_lt1 (fun a f => SweepCommit.traceFormC_smul_real R_sub hw₀_nn a f)
    (fun f => (hprimal f).1) (fun f => (hprimal f).2) hbdd_tr
  rw [← hX1_eq, htr_eq] at hdual_comp
  -- Identify `vecNormSq zA`, `zeroPadActive zA`, and `∑ p^{-2} ‖zA‖²` with `z`
  have hzA_norm : Traces.vecNormSq zA = Traces.vecNormSq z := by
    unfold Traces.vecNormSq
    let g : Torus3D H.L → ℝ := fun x => if hx : x ∈ st_comm.activeSet then ‖z ⟨x, hx⟩‖ ^ 2 else 0
    have h1 : ∑ i : {x // x ∈ st_pre.activeSet}, ‖zA i‖ ^ 2 = ∑ x ∈ st_pre.activeSet, g x := by
      rw [← Finset.sum_coe_sort st_pre.activeSet g]
      exact Finset.sum_congr rfl fun i _ => by dsimp only [zA, g]; split_ifs <;> simp
    have h2 : ∑ i : {x // x ∈ st_comm.activeSet}, ‖z i‖ ^ 2 = ∑ x ∈ st_comm.activeSet, g x := by
      rw [← Finset.sum_coe_sort st_comm.activeSet g]; exact Finset.sum_congr rfl fun i _ => by simp [g, i.2]
    rw [h1, h2]; exact (Finset.sum_subset hsurv_sub fun x _ hx => by simp [g, hx]).symm
  have hzA_zeroPad : st_pre.zeroPadActive zA = st_comm.zeroPadActive z := funext fun x => by
    unfold GlobalStageState.zeroPadActive zA
    by_cases hx : x ∈ st_comm.activeSet
    · simp [hx, hsurv_sub hx]
    · by_cases hxA : x ∈ st_pre.activeSet <;> simp [hx, hxA]
  have hzA_sumP : ∑ i : {x // x ∈ st_pre.activeSet}, (st_pre.siteP i.1)⁻¹ ^ 2 * ‖zA i‖ ^ 2 =
      ∑ i : {x // x ∈ st_comm.activeSet}, (st_comm.siteP i.1)⁻¹ ^ 2 * ‖z i‖ ^ 2 := by
    let g : Torus3D H.L → ℝ := fun x => if hx : x ∈ st_comm.activeSet then (st_pre.siteP x)⁻¹ ^ 2 * ‖z ⟨x, hx⟩‖ ^ 2 else 0
    have h1 : ∑ i : {x // x ∈ st_pre.activeSet}, (st_pre.siteP i.1)⁻¹ ^ 2 * ‖zA i‖ ^ 2 = ∑ x ∈ st_pre.activeSet, g x := by
      rw [← Finset.sum_coe_sort st_pre.activeSet g]
      exact Finset.sum_congr rfl fun i _ => by dsimp only [zA, g]; split_ifs <;> simp
    have h2 : ∑ i : {x // x ∈ st_comm.activeSet}, (st_comm.siteP i.1)⁻¹ ^ 2 * ‖z i‖ ^ 2 = ∑ x ∈ st_comm.activeSet, g x := by
      rw [← Finset.sum_coe_sort st_comm.activeSet g]
      exact Finset.sum_congr rfl fun i _ => by
        dsimp only [g]; rw [dite_eq_left i.2, applySimultaneousCommit_siteP_surv st_pre P.σ η V_del failPending i.2]
    rw [h1, h2]; exact (Finset.sum_subset hsurv_sub fun x _ hx => by simp [g, hx]).symm
  have hbroad := hleg.form_broad zA hzA_neut
  have hsharp := hD_pre1 zA hzA_neut
  rw [hzA_norm, hzA_zeroPad] at hbroad
  rw [hzA_sumP, hzA_zeroPad] at hsharp
  have h1p : 0 ≤ (1 + ε_comm)⁻¹ := inv_nonneg.mpr (by linarith)
  have h1m : 0 ≤ (1 - ε_comm)⁻¹ := inv_nonneg.mpr (by linarith)
  have htc : st_comm.t = st_pre.t := rfl
  have ht0c : st_comm.t0 = st_pre.t0 := rfl
  rw [htc, ht0c]
  refine ⟨?_, ?_, ?_⟩
  · calc (1 + ε_comm)⁻¹ * P.c_broad * _
        = (1 + ε_comm)⁻¹ * (P.c_broad * _) := by ring
      _ ≤ (1 + ε_comm)⁻¹ * st_pre.activeInvForm zA := mul_le_mul_of_nonneg_left hbroad.1 h1p
      _ ≤ st_comm.activeInvForm z := hdual_comp.1
  · calc st_comm.activeInvForm z
        ≤ (1 - ε_comm)⁻¹ * st_pre.activeInvForm zA := hdual_comp.2
      _ ≤ (1 - ε_comm)⁻¹ * (P.C_broad * _) := mul_le_mul_of_nonneg_left hbroad.2 h1m
      _ = (1 - ε_comm)⁻¹ * P.C_broad * _ := by ring
  · calc st_comm.activeInvForm z
        ≤ (1 - ε_comm)⁻¹ * st_pre.activeInvForm zA := hdual_comp.2
      _ ≤ (1 - ε_comm)⁻¹ * (D_pre1 * _ + C_s_pre1 * st_pre.t * _) := mul_le_mul_of_nonneg_left hsharp h1m
      _ = _ := by ring

end SimultaneousMultiBlockCommit

/-!
================================================================================
## Section 4: Second Reset, Energy-Cut & Conditional-Failure Bounds, and
Full `s → s + 1` Stage Transition (`StageState.StageTransitionOutput`)

================================================================================
-/

section SecondResetAndFullStageTransition

/-- For every `HorizonConfig P`, the clearing cutoff satisfies `H.J_clear < H.m` strictly
(since `t_m = t_0 q^m ≤ 3/4 < 1` forces `logClock t_m > 0`, contradicting `z_J ≤ z_m / 2` if `J = m`). -/
lemma J_clear_lt_m (P : ScaleParams) (H : HorizonConfig P) : H.J_clear < H.m := by
  refine lt_of_le_of_ne H.hJ_le fun hEq => ?_
  have htm_pos : 0 < H.clock H.m := H.clock_pos H.m
  have htm_lt1 : H.clock H.m < 1 := by
    have htm_eq : H.clock H.m = H.clock 0 * P.q ^ H.m := by
      unfold HorizonConfig.clock Replay.clockM; simp
    have hq34 : P.q ^ H.m ≤ 3 / 4 := H.hqm_le
    have ht0 : H.clock 0 ≤ 1 := H.ht0_le1
    have h0nn : 0 ≤ H.clock 0 := (H.clock_pos 0).le
    nlinarith
  have hz_pos : 0 < Replay.logClock (H.clock H.m) := by
    unfold Replay.logClock
    exact Real.log_pos (one_lt_one_div htm_pos htm_lt1)
  have hle := H.hJ_z_le
  rw [hEq] at hle
  change Replay.logClock (H.clock H.m) ≤ Replay.logClock (H.clock H.m) / 2 at hle
  linarith

/-- **Second Reset `LegalStageBoundary` Closure**:
Starting from a legal post-preliminary-reset state `st_pre1` at stage `s + 1 ≤ H.J_clear` and its
simultaneous multi-block commit `st_comm := applySimultaneousCommit st_pre1 P.σ η V_del failPending`,
wires `applySimultaneousCommit_preserves_coords`, `SweepReset.second_reset_sharp_margin_closure`,
and `SweepReset.postReset_legalStageBoundary` to prove **ALL 6 CLAUSES** of `StageState.LegalStageBoundary`
for `updateActiveR st_comm (r_comm + z₂) rStored₂` at stage `s + 1`. -/
theorem secondReset_legalStageBoundary (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool) {s : ℕ} (hs_clear : s + 1 ≤ H.J_clear)
    (st_pre1 : GlobalStageState H.L) (hleg1 : LegalStageBoundary P H η st_pre1) (hs_pre1 : st_pre1.stage = s + 1) (V_del failPending : Finset (Torus3D H.L))
    (hmetric_comm : ∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 - P.C_met * st_pre1.t ^ (-(103 / 100 : ℝ)) ≤
      ResetGeom.collapsedDist H.L (applySimultaneousCommit st_pre1 P.σ η V_del failPending).terminalSet x y)
    (hfrac_comm : H.L ^ 3 ≤ 2 * (applySimultaneousCommit st_pre1 P.σ η V_del failPending).activeSet.card)
    (hTT_comm : IsUnit (termBlockReal (applySimultaneousCommit st_pre1 P.σ η V_del failPending)).det)
    (z₂ rStored₂ : {i // i ∈ (applySimultaneousCommit st_pre1 P.σ η V_del failPending).activeSet} → ℂ)
    {c_r_pre C_r_pre A_min M_A M_A' M_G M_diag ρ_comm H_comm C_sp_comm c_broad_comm C_broad_comm D_sharp_comm C_sharp_comm θ₂ ψ₂ C₁ C₂ : ℝ}
    (hcr_pos : 0 < c_r_pre) (hcr_le : c_r_pre ≤ C_r_pre) (hcr12 : st_pre1.t * (c_r_pre / 2) ≤ 12)
    (hAmin : 0 < A_min) (hMA : 0 ≤ M_A) (hMA' : 0 ≤ M_A') (hMG : 0 ≤ M_G) (hMdiag : 0 ≤ M_diag)
    (hHcomm : 0 ≤ H_comm) (hCsp_comm : 0 ≤ C_sp_comm) (hcb_comm : 0 < c_broad_comm)
    (hθ0 : 0 ≤ θ₂) (hθ4 : θ₂ / c_r_pre ≤ 1 / 4) (hψ0 : 0 ≤ ψ₂) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hz₂ : ‖z₂‖ ≤ θ₂)
    (hBP₂ : ResetGeom.ResetParams.weightedBPlus (applySimultaneousCommit st_pre1 P.σ η V_del failPending).activeF st_pre1.t z₂ ≤ ψ₂)
    (hU_zero₂ : let st_comm := applySimultaneousCommit st_pre1 P.σ η V_del failPending; let r_comm : {i // i ∈ st_comm.activeSet} → ℂ := fun i => (st_comm.site i.1).rExact
      (stageResetParams st_comm (hleg1.t_eq ▸ H.clock_pos st_pre1.stage) (fun i hi => lt_of_lt_of_le P.hcell_pos ((applySimultaneousCommit_preserves_coords P H η st_pre1 hleg1 V_del failPending).2.2.2.2.2.2.2.2.1 i hi).1) hTT_comm).siteU (r_comm + z₂) = 0)
    (hstored₂ : ∀ i : {x // x ∈ (applySimultaneousCommit st_pre1 P.σ η V_del failPending).activeSet},
      ‖rStored₂ i - (((applySimultaneousCommit st_pre1 P.σ η V_del failPending).site i.1).rExact + z₂ i)‖ ≤ st_pre1.t ^ (5000 : ℕ))
    (hr_comm : ∀ i ∈ (applySimultaneousCommit st_pre1 P.σ η V_del failPending).activeSet,
      c_r_pre ≤ ((applySimultaneousCommit st_pre1 P.σ η V_del failPending).site i).rExact.im ∧ ((applySimultaneousCommit st_pre1 P.σ η V_del failPending).site i).rExact.im ≤ C_r_pre ∧ ‖((applySimultaneousCommit st_pre1 P.σ η V_del failPending).site i).rExact‖ ≤ C_r_pre)
    (hA_comm : ∀ i ∈ (applySimultaneousCommit st_pre1 P.σ η V_del failPending).activeSet, let st_comm := applySimultaneousCommit st_pre1 P.σ η V_del failPending
      A_min ≤ ‖st_comm.siteA i‖ ∧ ‖st_comm.siteA i‖ ≤ M_A ∧ ‖st_comm.siteA i - 1‖ ≤ 1 / 3 - (2 * P.M_aux + 2 * st_pre1.t * C_r_pre + st_pre1.t * θ₂) * θ₂)
    (hGdiag_comm : ∀ i ∈ (applySimultaneousCommit st_pre1 P.σ η V_del failPending).activeSet, ‖(applySimultaneousCommit st_pre1 P.σ η V_del failPending).fullRes i i‖ ≤ M_G)
    (hr_margin : P.c_r ≤ c_r_pre - θ₂ ∧ C_r_pre + θ₂ ≤ P.C_r)
    (hA_margin : let L_A := 2 * P.M_aux + 2 * st_pre1.t * C_r_pre + st_pre1.t * θ₂
      L_A * θ₂ ≤ A_min / 2 ∧ P.c_A ≤ A_min - L_A * θ₂ ∧ M_A + L_A * θ₂ ≤ M_A' ∧ M_A' ≤ P.C_A)
    (hκ_post : ∀ i : {x // x ∈ (applySimultaneousCommit st_pre1 P.σ η V_del failPending).activeSet},
      let st_comm := applySimultaneousCommit st_pre1 P.σ η V_del failPending; (st_comm.site i.1).kind = .coupled →
      let κ := ((st_comm.site i.1).a : ℂ) + ((st_comm.site i.1).rExact + z₂ i)⁻¹; P.c_κ ≤ -κ.im ∧ -κ.im ≤ P.C_κ ∧ ‖κ‖ ≤ P.C_κ)
    (hWdiag₂ : ∀ i : {x // x ∈ (applySimultaneousCommit st_pre1 P.σ η V_del failPending).activeSet},
      let st_comm := applySimultaneousCommit st_pre1 P.σ η V_del failPending
      let P_r := stageResetParams st_comm (hleg1.t_eq ▸ H.clock_pos st_pre1.stage) (fun j hj => lt_of_lt_of_le P.hcell_pos ((applySimultaneousCommit_preserves_coords P H η st_pre1 hleg1 V_del failPending).2.2.2.2.2.2.2.2.1 j hj).1) hTT_comm
      let r_comm : {x // x ∈ st_comm.activeSet} → ℂ := fun k => (st_comm.site k.1).rExact; ‖(P_r.siteWdiag (r_comm + z₂) i) ^ 2 - (P_r.siteWdiag r_comm i) ^ 2‖ ≤ M_diag)
    (hB_comm : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + (applySimultaneousCommit st_pre1 P.σ η V_del failPending).activeK)) ρ_comm)
    (hB_margin : let L_A := 2 * P.M_aux + 2 * st_pre1.t * C_r_pre + st_pre1.t * θ₂; let C_G := Real.sqrt (M_G / c_r_pre)
      ρ_comm + (st_pre1.t * M_diag + (4 * (M_A + M_A') * L_A * C_G ^ 2 + 6 * M_A ^ 2 * C_G ^ 2 / c_r_pre) * θ₂) / 2 ≤ P.ρ_shift)
    (hH_in : ∀ i : {x // x ∈ (applySimultaneousCommit st_pre1 P.σ η V_del failPending).activeSet}, (applySimultaneousCommit st_pre1 P.σ η V_del failPending).activeRowFourthSum i ≤ H_comm)
    (hH_margin : let L_A := 2 * P.M_aux + 2 * st_pre1.t * C_r_pre + st_pre1.t * θ₂; let C_row := max (1 / A_min) M_G; let C_G := Real.sqrt (M_G / c_r_pre)
      let C_4 := M_A' * Real.sqrt (4 * C_G * C_row ^ 2 / c_r_pre)
      ((1 + (L_A / A_min) * θ₂) * H_comm ^ (1 / 4 : ℝ) + C_4 * st_pre1.t ^ (1 / 4 : ℝ) * ψ₂) ^ 4 ≤ (3 / 4 : ℝ) * st_pre1.t ^ (1 + Freedman.deltaPar))
    (hsp_comm : ∀ i ∈ (applySimultaneousCommit st_pre1 P.σ η V_del failPending).activeSet, ∀ j ∈ (applySimultaneousCommit st_pre1 P.σ η V_del failPending).activeSet, i ≠ j →
      (applySimultaneousCommit st_pre1 P.σ η V_del failPending).activeOffDiagWnorm i j ≤ C_sp_comm * (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar))
    (hsp_near : let L_A := 2 * P.M_aux + 2 * st_pre1.t * C_r_pre + st_pre1.t * θ₂; let C_row := max (1 / A_min) M_G; let C_G := Real.sqrt (M_G / c_r_pre)
      (1 + (L_A / A_min) * θ₂) * C_sp_comm + 4 * M_A' * C_G * C_row * st_pre1.t ^ (-3 * Freedman.betaPar) * ψ₂ ≤ P.C_sp)
    (hmet_far : P.C_met * st_pre1.t ^ (-(103 / 100 : ℝ)) ≤ (1 / 4 : ℝ) * st_pre1.t ^ (-3 : ℝ))
    (hsp_far : M_A' * (4 / (st_pre1.t * (c_r_pre / 2))) * (384 / (c_r_pre * st_pre1.t)) * (6 / ((c_r_pre / 384) * st_pre1.t ^ (-2 : ℝ)) ^ 3) ≤ P.C_sp)
    (hbroad_comm : ∀ u : {x // x ∈ (applySimultaneousCommit st_pre1 P.σ η V_del failPending).activeSet} → ℂ, (∑ i, u i = 0) → let st_comm := applySimultaneousCommit st_pre1 P.σ η V_del failPending
      c_broad_comm * (Traces.vecNormSq u + st_pre1.t0 * st_pre1.t * TrialUpdates.torusInvLap H.L (st_comm.zeroPadActive u)) ≤ st_comm.activeInvForm u ∧
      st_comm.activeInvForm u ≤ C_broad_comm * (Traces.vecNormSq u + st_pre1.t0 * st_pre1.t * TrialUpdates.torusInvLap H.L (st_comm.zeroPadActive u)))
    (hsharp_comm : ∀ u : {x // x ∈ (applySimultaneousCommit st_pre1 P.σ η V_del failPending).activeSet} → ℂ, (∑ i, u i = 0) → let st_comm := applySimultaneousCommit st_pre1 P.σ η V_del failPending
      st_comm.activeInvForm u ≤ D_sharp_comm * (∑ i : {x // x ∈ st_comm.activeSet}, (st_comm.siteP i.1)⁻¹ ^ 2 * ‖u i‖ ^ 2) + C_sharp_comm * st_pre1.t * TrialUpdates.torusInvLap H.L (st_comm.zeroPadActive u))
    (hD_nn : 0 ≤ D_sharp_comm) (hD_pre_slack : D_sharp_comm ≤ 1 + P.q * (H.clock s) ^ Freedman.kPar + C₁ * (H.clock s) ^ (Freedman.aStarPar / 2))
    (hform_margin : let L_A := 2 * P.M_aux + 2 * st_pre1.t * C_r_pre + st_pre1.t * θ₂; let ε_form := (5 + 12 * (C_r_pre / c_r_pre) ^ 2) * (θ₂ / c_r_pre); let ε_p := 2 * θ₂ / c_r_pre + 2 * L_A * θ₂ / A_min
      ε_form < 1 ∧ ε_p < 1 ∧ P.c_broad ≤ (1 + ε_form)⁻¹ * c_broad_comm ∧ (1 - ε_form)⁻¹ * C_broad_comm ≤ P.C_broad ∧
      ((1 - ε_form)⁻¹ * (1 + ε_p) ^ 2 - 1) * D_sharp_comm ≤ C₂ * (H.clock s) ^ (Freedman.sPar / 2) * Real.log (2 / H.clock s) ∧ (1 - ε_form)⁻¹ * C_sharp_comm ≤ P.C_sharp)
    (ht_sweep : H.clock s ≤ (((P.q ^ Freedman.kPar - P.q) / 2) / C₁) ^ ((Freedman.aStarPar / 2 - Freedman.kPar)⁻¹))
    (ht_reset2 : let θ := (Freedman.sPar / 2 - Freedman.kPar) / 2; H.clock s ≤ (((P.q ^ Freedman.kPar - P.q) / 2) / (C₂ * (2 ^ θ / θ))) ^ (θ⁻¹)) :
    let st_comm := applySimultaneousCommit st_pre1 P.σ η V_del failPending; let r_comm : {i // i ∈ st_comm.activeSet} → ℂ := fun i => (st_comm.site i.1).rExact
    let st_next := updateActiveR st_comm (r_comm + z₂) rStored₂; st_next.stage = s + 1 ∧ LegalStageBoundary P H η st_next := by
  intro st_comm r_comm st_next
  have hco := applySimultaneousCommit_preserves_coords P H η st_pre1 hleg1 V_del failPending
  have hJ_lt := J_clear_lt_m P H; have hs_lt_m : st_comm.stage < H.m := by rw [hco.1, hs_pre1]; omega
  have ht_eq_q : st_comm.t = P.q * H.clock s := by rw [hco.2.1, hleg1.t_eq, hs_pre1, H.clock_succ s]
  let L_A : ℝ := 2 * P.M_aux + 2 * st_pre1.t * C_r_pre + st_pre1.t * θ₂
  let ε_form : ℝ := (5 + 12 * (C_r_pre / c_r_pre) ^ 2) * (θ₂ / c_r_pre); let ε_p : ℝ := 2 * θ₂ / c_r_pre + 2 * L_A * θ₂ / A_min
  have hεp0 : 0 ≤ ε_p := by
    have hLA : 0 ≤ L_A := by
      have : 0 ≤ C_r_pre := by linarith
      have : 0 ≤ st_pre1.t := (hleg1.t_eq ▸ H.clock_pos st_pre1.stage).le
      have : 0 ≤ P.M_aux := P.hMaux_pos.le
      dsimp only [L_A]; positivity
    dsimp only [ε_p]; positivity
  have hsharp_close : (1 - ε_form)⁻¹ * (1 + ε_p) ^ 2 * D_sharp_comm ≤ 1 + st_comm.t ^ Freedman.kPar := by
    rw [ht_eq_q]
    exact SweepReset.second_reset_sharp_margin_closure P.hq0 P.hq_lt1 hC₁ hC₂ (H.clock_pos s) (by dsimp only [ε_form]; positivity)
      hform_margin.1 hεp0 hD_pre_slack hD_nn hform_margin.2.2.2.2.1 ht_sweep ht_reset2
  refine ⟨by change st_comm.stage = s + 1; rw [hco.1, hs_pre1], SweepReset.postReset_legalStageBoundary P H η st_comm hs_lt_m.le
    (by rw [hco.2.1, hco.1]; exact hleg1.t_eq) (by rw [hco.2.2.1]; exact hleg1.t0_eq) (by rw [hco.2.2.2.1]; exact hleg1.E_mem)
    hco.2.2.2.2.1 hco.2.2.2.2.2.1 (fun hEq => absurd hEq hs_lt_m.ne) hco.2.2.2.2.2.2.2.2.1 hco.2.2.2.2.2.2.2.2.2.1
    hmetric_comm hfrac_comm hTT_comm z₂ rStored₂ hcr_pos hcr_le hcr12 hAmin hMA hMA' hMG hMdiag hHcomm hCsp_comm hcb_comm
    hθ0 hθ4 hψ0 hz₂ hBP₂ (by convert hU_zero₂ using 2) hstored₂ hr_comm hA_comm hGdiag_comm hr_margin hA_margin hκ_post
    (fun i => by convert hWdiag₂ i using 2) hB_comm hB_margin hH_in hH_margin hsp_comm hsp_near hmet_far hsp_far
    hbroad_comm hsharp_comm hD_nn ⟨hform_margin.1, hform_margin.2.1, hform_margin.2.2.1, hform_margin.2.2.2.1, hsharp_close, hform_margin.2.2.2.2.2⟩⟩

/-- **Full Clearing-Stage Cut-Cell Count Bound**:
Aggregates prior cuts, preliminary sweep tile cuts, first reset cuts, adaptive heat clearing cuts
across all small snapshot component anchors, second reset cuts, and terminal-block poles via
`SweepReset.stage_cuts_cellCount_le`. -/
theorem stage_clearing_cellCount_le {ι₁ ι₂ ι₃ ι₄ : Type*}
    (prevCuts termPoles : Finset ℝ)
    (sweepTiles : Finset ι₁) (sweepTileCuts : ι₁ → Finset ℝ) (B_tile : ℕ)
    (reset1Layers : Finset ι₂) (reset1Cuts : ι₂ → Finset ℝ) (B_r1 : ℕ)
    (clearAnchors : Finset ι₃) (heatTreeCuts : ι₃ → Finset ℝ) (B_heat : ℕ)
    (reset2Layers : Finset ι₄) (reset2Cuts : ι₄ → Finset ℝ) (B_r2 : ℕ)
    {B_prev B_poles : ℕ}
    (hprev : prevCuts.card ≤ B_prev)
    (htiles : ∀ a ∈ sweepTiles, (sweepTileCuts a).card ≤ B_tile)
    (hr1 : ∀ b ∈ reset1Layers, (reset1Cuts b).card ≤ B_r1)
    (hheat : ∀ c ∈ clearAnchors, (heatTreeCuts c).card ≤ B_heat)
    (hr2 : ∀ d ∈ reset2Layers, (reset2Cuts d).card ≤ B_r2)
    (hpoles : termPoles.card ≤ B_poles) :
    let allCuts : Finset ℝ :=
      prevCuts ∪ sweepTiles.biUnion sweepTileCuts ∪ reset1Layers.biUnion reset1Cuts ∪
        clearAnchors.biUnion heatTreeCuts ∪ reset2Layers.biUnion reset2Cuts ∪ termPoles
    Replay.cellCount allCuts ≤
      1 + B_prev + sweepTiles.card * B_tile + reset1Layers.card * B_r1 +
        clearAnchors.card * B_heat + reset2Layers.card * B_r2 + B_poles := by
  intro allCuts
  have h1 := SweepReset.stage_cuts_cellCount_le sweepTiles sweepTileCuts B_tile htiles
  have h2 := SweepReset.stage_cuts_cellCount_le reset1Layers reset1Cuts B_r1 hr1
  have h3 := SweepReset.stage_cuts_cellCount_le clearAnchors heatTreeCuts B_heat hheat
  have h4 := SweepReset.stage_cuts_cellCount_le reset2Layers reset2Cuts B_r2 hr2
  unfold Replay.cellCount at h1 h2 h3 h4 ⊢
  dsimp only [allCuts]
  have u1 := Finset.card_union_le (prevCuts ∪ sweepTiles.biUnion sweepTileCuts ∪ reset1Layers.biUnion reset1Cuts ∪ clearAnchors.biUnion heatTreeCuts ∪ reset2Layers.biUnion reset2Cuts) termPoles
  have u2 := Finset.card_union_le (prevCuts ∪ sweepTiles.biUnion sweepTileCuts ∪ reset1Layers.biUnion reset1Cuts ∪ clearAnchors.biUnion heatTreeCuts) (reset2Layers.biUnion reset2Cuts)
  have u3 := Finset.card_union_le (prevCuts ∪ sweepTiles.biUnion sweepTileCuts ∪ reset1Layers.biUnion reset1Cuts) (clearAnchors.biUnion heatTreeCuts)
  have u4 := Finset.card_union_le (prevCuts ∪ sweepTiles.biUnion sweepTileCuts) (reset1Layers.biUnion reset1Cuts)
  have u5 := Finset.card_union_le prevCuts (sweepTiles.biUnion sweepTileCuts)
  omega

/-- **Heat-Tree Branch Count & Schedule Bound Across Eligible Clearing Anchors**:
Directly instantiates `AdaptiveHeat.heat_tree_schedule_and_address_count` at clock `t' = H.clock (s + 1)`. -/
theorem clearing_anchor_heat_branch_card_le {C_in : ℝ} (hCin : 1 ≤ C_in) :
    ∃ (C_cells t_tree : ℝ), 0 ≤ C_cells ∧ 0 < t_tree ∧ t_tree ≤ 1 / 2 ∧
      ∀ {ι : Type*} (clearAnchors : Finset ι) {t' : ℝ}, 0 < t' → t' ≤ t_tree →
        let J_max : ℕ := Nat.ceil (4 * (1 + Replay.logClock t')) + 4
        let M_init : ℕ := Nat.ceil (C_in * t' ^ (-6040 : ℝ)) + 1
        let M_child : ℕ := Nat.ceil (4 * t' ^ (-80 : ℝ)) + 1
        HeatScores.scheduleTau t' J_max ≤ Real.exp (-2 * t' ^ (-(106 / 100 : ℝ))) ∧
        (clearAnchors.card : ℝ) * ((Finset.univ : Finset (AdaptiveHeat.HeatBranchAddr M_init M_child J_max)).card : ℝ) ≤
          (clearAnchors.card : ℝ) * Real.exp (C_cells * (1 + Replay.logClock t') ^ 2) := by
  obtain ⟨C_cells, t_tree, hCc, htt0, htt1, htree⟩ := AdaptiveHeat.heat_tree_schedule_and_address_count hCin
  refine ⟨C_cells, t_tree, hCc, htt0, htt1, fun clearAnchors t' ht0 ht_le => ?_⟩
  obtain ⟨htau, hcard⟩ := htree t' ht0 ht_le
  refine ⟨htau, ?_⟩
  have heq : (Finset.univ : Finset (AdaptiveHeat.HeatBranchAddr (Nat.ceil (C_in * t' ^ (-6040 : ℝ)) + 1)
      (Nat.ceil (4 * t' ^ (-80 : ℝ)) + 1) (Nat.ceil (4 * (1 + Replay.logClock t')) + 4))).card =
      (Nat.ceil (C_in * t' ^ (-6040 : ℝ)) + 1) * (Nat.ceil (4 * t' ^ (-80 : ℝ)) + 1) ^
        (Nat.ceil (4 * (1 + Replay.logClock t')) + 4) := by
    simp [AdaptiveHeat.HeatBranchAddr, Fintype.card_prod, Fintype.card_fin]
  rw [heq]
  exact mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg _)

/-- **Per-Stage Conditional Clearing Failure Probability Bound**:
1. Single-component conditional failure probability `≤ ENNReal.ofReal (Real.exp (-t' ^ (-heatFailExp)))`
   plus all-energy `StageState.HeatClearingSuccessBounds` is exported directly from
   `AdaptiveHeat.adaptive_heat_clearing_master_theorem`.
2. Finite union bound over all small eligible snapshot components `comps` on `Torus3D H.L`
   (`comps.card ≤ H.L ^ 3` when pairwise disjoint & nonempty) gives total per-stage numerical failure
   probability `≤ ENNReal.ofReal ((H.L ^ 3 : ℝ) * Real.exp (-t' ^ (-HeatDynamics.heatFailExp)))`! -/
theorem stage_clearing_union_fail_prob_le {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {ι : Type*} [DecidableEq ι]
    (comps : Finset ι) (B_of : ι → Finset (Torus3D L))
    (hB_ne : ∀ c ∈ comps, (B_of c).Nonempty)
    (hB_disj : ∀ c₁ ∈ comps, ∀ c₂ ∈ comps, c₁ ≠ c₂ → Disjoint (B_of c₁) (B_of c₂))
    (Fail : ι → Set Ω) (t' : ℝ)
    (hfail_each : ∀ c ∈ comps, μ (Fail c) ≤ ENNReal.ofReal (Real.exp (-t' ^ (-HeatDynamics.heatFailExp)))) :
    μ (⋃ c ∈ comps, Fail c) ≤
      ENNReal.ofReal ((comps.card : ℝ) * Real.exp (-t' ^ (-HeatDynamics.heatFailExp))) ∧
    μ (⋃ c ∈ comps, Fail c) ≤
      ENNReal.ofReal (((L : ℝ) ^ 3) * Real.exp (-t' ^ (-HeatDynamics.heatFailExp))) := by
  have hcard_le : comps.card ≤ L ^ 3 := by
    have hdisj : Set.PairwiseDisjoint (comps : Set ι) B_of := fun c₁ h1 c₂ h2 hne => hB_disj c₁ h1 c₂ h2 hne
    have h1 : comps.card ≤ (comps.biUnion B_of).card := by
      rw [Finset.card_biUnion hdisj]
      calc comps.card = ∑ _c ∈ comps, (1 : ℕ) := by simp
        _ ≤ ∑ c ∈ comps, (B_of c).card := Finset.sum_le_sum fun c hc => Finset.card_pos.mpr (hB_ne c hc)
    have h2 : (comps.biUnion B_of).card ≤ Fintype.card (Torus3D L) := Finset.card_le_univ _
    rw [TraceBridge.card_torus3D] at h2
    exact h1.trans h2
  have hunion : μ (⋃ c ∈ comps, Fail c) ≤
      ENNReal.ofReal ((comps.card : ℝ) * Real.exp (-t' ^ (-HeatDynamics.heatFailExp))) := by
    refine (measure_biUnion_finset_le comps Fail).trans ((Finset.sum_le_sum hfail_each).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ⟨hunion, hunion.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hcardR : (comps.card : ℝ) ≤ (L : ℝ) ^ 3 := by exact_mod_cast hcard_le
  exact mul_le_mul_of_nonneg_right hcardR (Real.exp_pos _).le

/-- Direct M4 re-export of `AdaptiveHeat.adaptive_heat_clearing_master_theorem`
supplying uniform `(C_cells, C_out, t_star)` for all stage-clearing boxes `mkHeatBoxInput`. -/
abbrev stage_clearing_master_heat_package := @AdaptiveHeat.adaptive_heat_clearing_master_theorem

/-- **Clearing Stage Transition (`s → s + 1`, `s + 1 ≤ H.J_clear`)**:
Constructs a complete `StageState.StageTransitionOutput P H η s` whose post-stage state is
`updateActiveR (applySimultaneousCommit (st_pre1 E) P.σ η (V_del E) (failPending E)) (r_comm E + z₂ E) (rStored₂ E)`,
automatically certifying cell-constancy of `activeSet` from cell-constancy of `(st_pre1 E).activeSet` and `V_del E`! -/
def clearing_stage_transition (P : ScaleParams) (H : HorizonConfig P)
    (η : Torus3D H.L → Bool) (s : ℕ)
    (st_pre1 : ℝ → GlobalStageState H.L)
    (V_del failPending : ℝ → Finset (Torus3D H.L))
    (z₂ rStored₂ : (E : ℝ) →
      {i // i ∈ (applySimultaneousCommit (st_pre1 E) P.σ η (V_del E) (failPending E)).activeSet} → ℂ)
    (stageCuts : Finset ℝ) (cellBound : ℕ)
    (hlegal : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (stageCuts : Set ℝ) →
      let st_comm := applySimultaneousCommit (st_pre1 E) P.σ η (V_del E) (failPending E)
      let st_next := updateActiveR st_comm (fun i => (st_comm.site i.1).rExact + z₂ E i) (rStored₂ E)
      st_next.stage = s + 1 ∧ LegalStageBoundary P H η st_next)
    (hpre1_active_const : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v,
      Replay.sameCell stageCuts E₁ E₂ → (st_pre1 E₁).activeSet = (st_pre1 E₂).activeSet)
    (hVdel_const : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v,
      Replay.sameCell stageCuts E₁ E₂ → V_del E₁ = V_del E₂) :
    StageTransitionOutput P H η s where
  nextState := fun E =>
    let st_comm := applySimultaneousCommit (st_pre1 E) P.σ η (V_del E) (failPending E)
    updateActiveR st_comm (fun i => (st_comm.site i.1).rExact + z₂ E i) (rStored₂ E)
  stageCuts := stageCuts
  cellBound := cellBound
  legal_next := hlegal
  active_const_on_cells := fun E₁ h1 E₂ h2 hsame => by
    change (applySimultaneousCommit (st_pre1 E₁) P.σ η (V_del E₁) (failPending E₁)).activeSet =
      (applySimultaneousCommit (st_pre1 E₂) P.σ η (V_del E₂) (failPending E₂)).activeSet
    rw [applySimultaneousCommit_activeSet, applySimultaneousCommit_activeSet,
      hpre1_active_const E₁ h1 E₂ h2 hsame, hVdel_const E₁ h1 E₂ h2 hsame]

/-- **Unified Single-Stage Transition `s → s + 1`**:
Dispatches cleanly on `s + 1 ≤ H.J_clear`:
* **Clearing stages (`s + 1 ≤ H.J_clear`)**: preliminary sweep + first reset + snapshot heat clearing +
  simultaneous multi-block commit + second reset (`clearing_stage_transition`).
* **Post-cutoff stages (`H.J_clear < s + 1`)**: preliminary sweep + first reset only (`nonClearing_stage_transition`).
Returns `StageState.StageTransitionOutput P H η s` for the induction in M5 (`MultiscaleInduction.lean`). -/
def single_stage_transition (P : ScaleParams) (H : HorizonConfig P)
    (η : Torus3D H.L → Bool) (s : ℕ)
    (clearBranch : s + 1 ≤ H.J_clear → StageTransitionOutput P H η s)
    (nonClearBranch : ¬ (s + 1 ≤ H.J_clear) → StageTransitionOutput P H η s) :
    StageTransitionOutput P H η s :=
  if h : s + 1 ≤ H.J_clear then clearBranch h else nonClearBranch h

lemma single_stage_transition_cellCount_le (P : ScaleParams) (H : HorizonConfig P)
    (η : Torus3D H.L → Bool) (s : ℕ)
    (clearBranch : s + 1 ≤ H.J_clear → StageTransitionOutput P H η s)
    (nonClearBranch : ¬ (s + 1 ≤ H.J_clear) → StageTransitionOutput P H η s)
    (hc_bound : ∀ h : s + 1 ≤ H.J_clear, Replay.cellCount (clearBranch h).stageCuts ≤ (clearBranch h).cellBound)
    (hn_bound : ∀ h : ¬ (s + 1 ≤ H.J_clear), Replay.cellCount (nonClearBranch h).stageCuts ≤ (nonClearBranch h).cellBound) :
    let out := single_stage_transition P H η s clearBranch nonClearBranch
    Replay.cellCount out.stageCuts ≤ out.cellBound := by
  intro out; dsimp only [out, single_stage_transition]
  split_ifs with h
  · exact hc_bound h
  · exact hn_bound h

end SecondResetAndFullStageTransition

end

end Anderson3D.StageTrans
