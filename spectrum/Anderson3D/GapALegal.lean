import Anderson3D.GapALegalBuffer

/-!
# Part A: legality of the post-sweep first reset from a sweep outcome

This file reduces the legality step of Part A (`StageTrans.prelimSweep_and_firstReset_legal`,
then `StageTrans.nonClearing_stage_transition`) to two bundles on the post-sweep, pre-reset
state `st_sw`.

* `PreResetLocal`: the per-site combinatorial hypotheses (`hterm_sw, hcoupled_sw, hend_sw,
  hell_sw, ha_sw`). These are **proved** from an abstract `SweepOutcome`: the sequence of site
  configurations after each committed tile step, with local per-step facts (terminals frozen or
  installed true, coupled sites refreshed or untouched, conversions set `ℓ` in range, `a` buffered,
  every coupled survivor covered by a refreshing step). The proof is an induction over the tile
  order (`SweepOutcome.local_of_outcome`).
* `PreResetAnalytic`: the remaining (geometric, analytic transfer/summation, reset solution and
  constant-margin) hypotheses, verbatim. `hU_zero₁` and `hWdiag` are stated for all positivity
  and invertibility proofs (proof irrelevance), so they do not depend on the `hell_sw` field.

`legal_of_local_analytic` gives `stage = s + 1 ∧ LegalStageBoundary` of
`updateActiveR st_sw (rExact + z₁) rStored₁` (the `legal_reset` field of `GapA.SweepExecution`).
It discharges the tile/summation block of `prelimSweep_and_firstReset_legal` trivially, because
that block only feeds the first conjunct and is not linked to `st_sw`. `stageTransition_of_bounds`
packages the per-energy result through `nonClearing_stage_transition`.
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset
open AndersonTools

noncomputable section

/-! ## 1. The two pre-reset bundles -/

/-- Per-site combinatorial hypotheses of `prelimSweep_and_firstReset_legal` (group B). -/
structure PreResetLocal (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool)
    (st : GlobalStageState H.L) : Prop where
  hterm : ∀ i ∈ st.terminalSet, (st.site i).a = P.σ * Anderson3D.signVal (η i)
  hcoupled : ∀ i ∈ st.activeSet, (st.site i).kind = .coupled →
    (st.site i).a ^ 2 + st.t = Replay.lambdaSq P.σ P.q H.m
  hend : st.stage = H.m → st.pendingSet = ∅ → ∀ i ∈ st.activeSet,
    (st.site i).kind = .coupled ∧ (st.site i).a = P.σ * Anderson3D.signVal (η i)
  hell : ∀ i ∈ st.activeSet, P.c_ell ≤ (st.site i).ℓ ∧ (st.site i).ℓ ≤ P.C_ell
  ha : ∀ i ∈ st.activeSet, |(st.site i).a| ≤ P.M_aux

/-- All remaining hypotheses of `prelimSweep_and_firstReset_legal` on the post-sweep state
(groups A, C, D, E, F), with the constants as data. -/
structure PreResetAnalytic (P : ScaleParams) (H : HorizonConfig P) (s : ℕ)
    (st_sweep : GlobalStageState H.L) (z₁ rStored₁ : {i // i ∈ st_sweep.activeSet} → ℂ) where
  hstage_sw : st_sweep.stage = s + 1
  ht_sw : st_sweep.t = H.clock (s + 1)
  ht0_sw : st_sweep.t0 = H.clock 0
  hE_sw : st_sweep.E ∈ Set.Ioo P.u P.v
  hmetric_sw : ∀ x y : Torus3D H.L, (ResetGeom.torusL1Dist H.L x y : ℝ) / 2 -
    P.C_met * st_sweep.t ^ (-(103 / 100 : ℝ)) ≤ ResetGeom.collapsedDist H.L st_sweep.terminalSet x y
  hfrac_sw : H.L ^ 3 ≤ 2 * st_sweep.activeSet.card
  hTT_sw : IsUnit (termBlockReal st_sweep).det
  c_r_pre : ℝ
  C_r_pre : ℝ
  A_min : ℝ
  M_A : ℝ
  M_A' : ℝ
  M_G : ℝ
  M_diag : ℝ
  ρ_pre : ℝ
  H_pre : ℝ
  C_sp_pre : ℝ
  c_broad_pre : ℝ
  C_broad_pre : ℝ
  D_sharp_pre : ℝ
  C_sharp_pre : ℝ
  D_pre1 : ℝ
  C_s_pre1 : ℝ
  θ₁ : ℝ
  ψ₁ : ℝ
  hcr_pos : 0 < c_r_pre
  hcr_le : c_r_pre ≤ C_r_pre
  hcr12 : st_sweep.t * (c_r_pre / 2) ≤ 12
  hAmin : 0 < A_min
  hMA : 0 ≤ M_A
  hMA' : 0 ≤ M_A'
  hMG : 0 ≤ M_G
  hMdiag : 0 ≤ M_diag
  hHpre : 0 ≤ H_pre
  hCsp_pre : 0 ≤ C_sp_pre
  hcb_pre : 0 < c_broad_pre
  hθ0 : 0 ≤ θ₁
  hθ4 : θ₁ / c_r_pre ≤ 1 / 4
  hψ0 : 0 ≤ ψ₁
  hz₁ : ‖z₁‖ ≤ θ₁
  hBP₁ : ResetGeom.ResetParams.weightedBPlus st_sweep.activeF st_sweep.t z₁ ≤ ψ₁
  hU_zero₁ : ∀ (ht : 0 < st_sweep.t) (hℓ : ∀ i ∈ st_sweep.activeSet, 0 < (st_sweep.site i).ℓ)
    (hTT : IsUnit (termBlockReal st_sweep).det),
    (stageResetParams st_sweep ht hℓ hTT).siteU ((fun i => (st_sweep.site i.1).rExact) + z₁) = 0
  hstored₁ : ∀ i : {x // x ∈ st_sweep.activeSet},
    ‖rStored₁ i - ((st_sweep.site i.1).rExact + z₁ i)‖ ≤ st_sweep.t ^ (5000 : ℕ)
  hr_pre : ∀ i ∈ st_sweep.activeSet, c_r_pre ≤ (st_sweep.site i).rExact.im ∧
    (st_sweep.site i).rExact.im ≤ C_r_pre ∧ ‖(st_sweep.site i).rExact‖ ≤ C_r_pre
  hA_pre : ∀ i ∈ st_sweep.activeSet, A_min ≤ ‖st_sweep.siteA i‖ ∧ ‖st_sweep.siteA i‖ ≤ M_A ∧
    ‖st_sweep.siteA i - 1‖ ≤ 1 / 3 - (2 * P.M_aux + 2 * st_sweep.t * C_r_pre + st_sweep.t * θ₁) * θ₁
  hGdiag : ∀ i ∈ st_sweep.activeSet, ‖st_sweep.fullRes i i‖ ≤ M_G
  hr_margin : P.c_r ≤ c_r_pre - θ₁ ∧ C_r_pre + θ₁ ≤ P.C_r
  hA_margin : let L_A := 2 * P.M_aux + 2 * st_sweep.t * C_r_pre + st_sweep.t * θ₁
    L_A * θ₁ ≤ A_min / 2 ∧ P.c_A ≤ A_min - L_A * θ₁ ∧ M_A + L_A * θ₁ ≤ M_A' ∧ M_A' ≤ P.C_A
  hκ_post : ∀ i : {x // x ∈ st_sweep.activeSet}, (st_sweep.site i.1).kind = .coupled →
    let κ := ((st_sweep.site i.1).a : ℂ) + ((st_sweep.site i.1).rExact + z₁ i)⁻¹
    P.c_κ ≤ -κ.im ∧ -κ.im ≤ P.C_κ ∧ ‖κ‖ ≤ P.C_κ
  hWdiag : ∀ (ht : 0 < st_sweep.t) (hℓ : ∀ i ∈ st_sweep.activeSet, 0 < (st_sweep.site i).ℓ)
    (hTT : IsUnit (termBlockReal st_sweep).det) (i : {x // x ∈ st_sweep.activeSet}),
    ‖((stageResetParams st_sweep ht hℓ hTT).siteWdiag
        ((fun k => (st_sweep.site k.1).rExact) + z₁) i) ^ 2 -
      ((stageResetParams st_sweep ht hℓ hTT).siteWdiag (fun k => (st_sweep.site k.1).rExact) i) ^ 2‖
      ≤ M_diag
  hB_pre : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + st_sweep.activeK)) ρ_pre
  hB_margin : let L_A := 2 * P.M_aux + 2 * st_sweep.t * C_r_pre + st_sweep.t * θ₁
    let C_G := Real.sqrt (M_G / c_r_pre)
    ρ_pre + (st_sweep.t * M_diag + (4 * (M_A + M_A') * L_A * C_G ^ 2 + 6 * M_A ^ 2 * C_G ^ 2 / c_r_pre) * θ₁) / 2 ≤ P.ρ_shift
  hH_in : ∀ i : {x // x ∈ st_sweep.activeSet}, st_sweep.activeRowFourthSum i ≤ H_pre
  hH_margin : let L_A := 2 * P.M_aux + 2 * st_sweep.t * C_r_pre + st_sweep.t * θ₁
    let C_row := max (1 / A_min) M_G; let C_G := Real.sqrt (M_G / c_r_pre)
    let C_4 := M_A' * Real.sqrt (4 * C_G * C_row ^ 2 / c_r_pre)
    ((1 + (L_A / A_min) * θ₁) * H_pre ^ (1 / 4 : ℝ) + C_4 * st_sweep.t ^ (1 / 4 : ℝ) * ψ₁) ^ 4 ≤
      (3 / 4 : ℝ) * st_sweep.t ^ (1 + Freedman.deltaPar)
  hsp_pre : ∀ i ∈ st_sweep.activeSet, ∀ j ∈ st_sweep.activeSet, i ≠ j →
    st_sweep.activeOffDiagWnorm i j ≤ C_sp_pre * (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar)
  hsp_near : let L_A := 2 * P.M_aux + 2 * st_sweep.t * C_r_pre + st_sweep.t * θ₁
    let C_row := max (1 / A_min) M_G; let C_G := Real.sqrt (M_G / c_r_pre)
    (1 + (L_A / A_min) * θ₁) * C_sp_pre + 4 * M_A' * C_G * C_row * st_sweep.t ^ (-3 * Freedman.betaPar) * ψ₁ ≤ P.C_sp
  hmet_far : P.C_met * st_sweep.t ^ (-(103 / 100 : ℝ)) ≤ (1 / 4 : ℝ) * st_sweep.t ^ (-3 : ℝ)
  hsp_far : M_A' * (4 / (st_sweep.t * (c_r_pre / 2))) * (384 / (c_r_pre * st_sweep.t)) *
    (6 / ((c_r_pre / 384) * st_sweep.t ^ (-2 : ℝ)) ^ 3) ≤ P.C_sp
  hbroad_pre : ∀ u : {x // x ∈ st_sweep.activeSet} → ℂ, (∑ i, u i = 0) →
    c_broad_pre * (Traces.vecNormSq u + st_sweep.t0 * st_sweep.t * TrialUpdates.torusInvLap H.L (st_sweep.zeroPadActive u)) ≤ st_sweep.activeInvForm u ∧
    st_sweep.activeInvForm u ≤ C_broad_pre * (Traces.vecNormSq u + st_sweep.t0 * st_sweep.t * TrialUpdates.torusInvLap H.L (st_sweep.zeroPadActive u))
  hsharp_pre : ∀ u : {x // x ∈ st_sweep.activeSet} → ℂ, (∑ i, u i = 0) →
    st_sweep.activeInvForm u ≤ D_sharp_pre * (∑ i : {x // x ∈ st_sweep.activeSet}, (st_sweep.siteP i.1)⁻¹ ^ 2 * ‖u i‖ ^ 2) +
      C_sharp_pre * st_sweep.t * TrialUpdates.torusInvLap H.L (st_sweep.zeroPadActive u)
  hDsharp_nn : 0 ≤ D_sharp_pre
  hform_margin : let L_A := 2 * P.M_aux + 2 * st_sweep.t * C_r_pre + st_sweep.t * θ₁
    let ε_form := (5 + 12 * (C_r_pre / c_r_pre) ^ 2) * (θ₁ / c_r_pre)
    let ε_p := 2 * θ₁ / c_r_pre + 2 * L_A * θ₁ / A_min
    ε_form < 1 ∧ ε_p < 1 ∧ P.c_broad ≤ (1 + ε_form)⁻¹ * c_broad_pre ∧ (1 - ε_form)⁻¹ * C_broad_pre ≤ P.C_broad ∧
    (1 - ε_form)⁻¹ * (1 + ε_p) ^ 2 * D_sharp_pre ≤ D_pre1 ∧ D_pre1 ≤ 1 + st_sweep.t ^ Freedman.kPar ∧
    (1 - ε_form)⁻¹ * C_sharp_pre ≤ C_s_pre1 ∧ C_s_pre1 ≤ P.C_sharp

/-! ## 2. Legality of the first reset -/

/-- **Legality of the post-sweep first reset** (the `legal_reset` field of
`GapA.SweepExecution`, and the `hlegal` input of `nonClearing_stage_transition`), via
`StageTrans.prelimSweep_and_firstReset_legal` with the decoupled summation block discharged
trivially (`ι = PEmpty`). -/
theorem legal_of_local_analytic (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool)
    {s : ℕ} (hs_lt : s < H.m) (st_in : GlobalStageState H.L)
    (hleg_in : LegalStageBoundary P H η st_in) (hs_in : st_in.stage = s)
    (st_sweep : GlobalStageState H.L) (z₁ rStored₁ : {i // i ∈ st_sweep.activeSet} → ℂ)
    (Loc : PreResetLocal P H η st_sweep) (An : PreResetAnalytic P H s st_sweep z₁ rStored₁) :
    (updateActiveR st_sweep (fun i => (st_sweep.site i.1).rExact + z₁ i) rStored₁).stage = s + 1 ∧
      LegalStageBoundary P H η
        (updateActiveR st_sweep (fun i => (st_sweep.site i.1).rExact + z₁ i) rStored₁) := by
  have ht_in : st_in.t = H.clock s := by rw [hleg_in.t_eq, hs_in]
  have htpos : 0 < st_in.t := ht_in ▸ H.clock_pos s
  have hCsp : 0 ≤ P.C_sp := by
    have h := An.hsp_far
    have hpos : 0 ≤ An.M_A' * (4 / (st_sweep.t * (An.c_r_pre / 2))) * (384 / (An.c_r_pre * st_sweep.t)) *
        (6 / ((An.c_r_pre / 384) * st_sweep.t ^ (-2 : ℝ)) ^ 3) := by
      have hts : 0 < st_sweep.t := An.ht_sw ▸ H.clock_pos (s + 1)
      have hc := An.hcr_pos
      have := An.hMA'
      positivity
    linarith
  have h := StageTrans.prelimSweep_and_firstReset_legal P H η hs_lt st_in st_sweep hleg_in hs_in
    (ι := PEmpty.{1}) (∅ : Finset PEmpty.{1}) (fun x => x.elim)
    (M_ov := 0) (U_end := 0) (H_end := 0) (W_end := P.C_sp) (C_conv := 0) (δ_tail := 0)
    (by simp) (fun _ => 0) (Real.rpow_nonneg htpos.le _)
    (fun _ _ _ => Real.rpow_nonneg htpos.le _)
    (by simp) (by simp; positivity) (by simp) (by simp; positivity) (by simp; positivity)
    An.hstage_sw An.ht_sw An.ht0_sw An.hE_sw Loc.hterm Loc.hcoupled Loc.hend Loc.hell Loc.ha
    An.hmetric_sw An.hfrac_sw An.hTT_sw z₁ rStored₁
    An.hcr_pos An.hcr_le An.hcr12 An.hAmin An.hMA An.hMA' An.hMG An.hMdiag An.hHpre An.hCsp_pre
    An.hcb_pre An.hθ0 An.hθ4 An.hψ0 An.hz₁ An.hBP₁ (An.hU_zero₁ _ _ _) An.hstored₁ An.hr_pre
    An.hA_pre An.hGdiag An.hr_margin An.hA_margin An.hκ_post (An.hWdiag _ _ _) An.hB_pre
    An.hB_margin An.hH_in An.hH_margin An.hsp_pre An.hsp_near An.hmet_far An.hsp_far
    An.hbroad_pre An.hsharp_pre An.hDsharp_nn An.hform_margin
  exact h.2

/-- **Stage transition from per-energy pre-reset bundles** (`nonClearing_stage_transition`). -/
def stageTransition_of_bounds (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool)
    {s : ℕ} (hs_lt : s < H.m) (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ)
    (hleg_in : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (prevCuts : Set ℝ) →
      (st_in E).stage = s ∧ LegalStageBoundary P H η (st_in E))
    (st_sweep : ℝ → GlobalStageState H.L)
    (z₁ rStored₁ : (E : ℝ) → {i // i ∈ (st_sweep E).activeSet} → ℂ)
    (stageCuts : Finset ℝ) (cellBound : ℕ) (hprev : prevCuts ⊆ stageCuts)
    (hLoc : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (stageCuts : Set ℝ) → PreResetLocal P H η (st_sweep E))
    (hAn : ∀ E ∈ Set.Ioo P.u P.v, E ∉ (stageCuts : Set ℝ) →
      Nonempty (PreResetAnalytic P H s (st_sweep E) (z₁ E) (rStored₁ E)))
    (hactive_const : ∀ E₁ ∈ Set.Ioo P.u P.v, ∀ E₂ ∈ Set.Ioo P.u P.v,
      Replay.sameCell stageCuts E₁ E₂ → (st_sweep E₁).activeSet = (st_sweep E₂).activeSet) :
    StageTransitionOutput P H η s :=
  StageTrans.nonClearing_stage_transition P H η s st_sweep z₁ rStored₁ stageCuts cellBound
    (fun E hE hc => by
      have hcp : E ∉ (prevCuts : Set ℝ) := fun h => hc (hprev h)
      obtain ⟨hs_in, hleg⟩ := hleg_in E hE hcp
      obtain ⟨An⟩ := hAn E hE hc
      exact legal_of_local_analytic P H η hs_lt (st_in E) hleg hs_in (st_sweep E) (z₁ E)
        (rStored₁ E) (hLoc E hE hc) An)
    hactive_const

/-! ## 3. Abstract sweep outcome and the tile-order induction for group B -/

/-- The report of a refreshed coupled site at stage `s + 1`: consistent with the new clock, and
equal to the true value at the horizon. -/
def FreshReport (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool) (s : ℕ)
    (i : Torus3D H.L) (a : ℝ) : Prop :=
  a ^ 2 + H.clock (s + 1) = Replay.lambdaSq P.σ P.q H.m ∧
    (s + 1 = H.m → a = P.σ * Anderson3D.signVal (η i))

/-- **Abstract outcome of one ordinary sweep** from `st_in` (stage `s`) to stage `s + 1`:
site configurations `states k` after the `k`-th committed tile step (a step is a tile's final
committed action: a successful trial, or rollback + pending marks + the successful all-auxiliary
retry), with the local per-step facts a sweep step guarantees. -/
structure SweepOutcome (P : ScaleParams) (H : HorizonConfig P) (Bf : StageBuffers P H)
    (η : Torus3D H.L → Bool) (s : ℕ) (st_in : GlobalStageState H.L) where
  n : ℕ
  states : ℕ → Torus3D H.L → SiteData
  init : states 0 = st_in.site
  /-- Terminal sites are never modified. -/
  term_keep : ∀ k < n, ∀ i, (states k i).kind = .terminal → states (k + 1) i = states k i
  /-- Newly installed terminals carry the true value. -/
  term_new : ∀ k < n, ∀ i, (states (k + 1) i).kind = .terminal → (states k i).kind ≠ .terminal →
    (states (k + 1) i).a = P.σ * Anderson3D.signVal (η i)
  /-- A coupled site after a step was coupled before, with untouched or refreshed report. -/
  coupled_step : ∀ k < n, ∀ i, (states (k + 1) i).kind = .coupled →
    (states k i).kind = .coupled ∧
      ((states (k + 1) i).a = (states k i).a ∨ FreshReport P H η s i (states (k + 1) i).a)
  /-- `ℓ` untouched or set into range (conversion). -/
  ell_step : ∀ k < n, ∀ i, (states (k + 1) i).kind ≠ .terminal →
    (states (k + 1) i).ℓ = (states k i).ℓ ∨
      (P.c_ell ≤ (states (k + 1) i).ℓ ∧ (states (k + 1) i).ℓ ≤ P.C_ell)
  /-- `a` untouched or inside the next-stage buffer (discharged per slot by
  `aux_drift_buffered` for auxiliary slots and by `|a| ≤ λ` for coupled ones). -/
  a_step : ∀ k < n, ∀ i, (states (k + 1) i).kind ≠ .terminal →
    (states (k + 1) i).a = (states k i).a ∨ |(states (k + 1) i).a| ≤ Bf.M_aux (s + 1)
  /-- Every coupled survivor was refreshed by some step (its tile's committed success). -/
  coverage : ∀ i, (states n i).kind = .coupled →
    ∃ k < n, ((states (k + 1) i).kind = .coupled → FreshReport P H η s i (states (k + 1) i).a)
  /-- At the last stage, auxiliary survivors are pending at sweep end. -/
  aux_pending : s + 1 = H.m → ∀ i, (states n i).kind = .auxiliary → (states n i).pending = true

namespace SweepOutcome

variable {P : ScaleParams} {H : HorizonConfig P} {Bf : StageBuffers P H}
  {η : Torus3D H.L → Bool} {s : ℕ} {st_in : GlobalStageState H.L}

lemma nonterm_prev (O : SweepOutcome P H Bf η s st_in) {k : ℕ} (hk : k < O.n) {i : Torus3D H.L}
    (h : (O.states (k + 1) i).kind ≠ .terminal) : (O.states k i).kind ≠ .terminal := by
  intro ht; exact h (by rw [O.term_keep k hk i ht]; exact ht)

theorem term_inv (O : SweepOutcome P H Bf η s st_in) (hleg : LegalStageBoundary P H η st_in) :
    ∀ k ≤ O.n, ∀ i, (O.states k i).kind = .terminal →
      (O.states k i).a = P.σ * Anderson3D.signVal (η i) := by
  intro k
  induction k with
  | zero =>
    intro _ i hi
    rw [O.init] at hi ⊢
    exact hleg.term_true i (by simp [GlobalStageState.terminalSet, hi])
  | succ k ih =>
    intro hk i hi
    by_cases hprev : (O.states k i).kind = .terminal
    · rw [O.term_keep k hk i hprev]; exact ih (by omega) i hprev
    · exact O.term_new k hk i hi hprev

theorem ell_inv (O : SweepOutcome P H Bf η s st_in) (hleg : LegalStageBoundary P H η st_in) :
    ∀ k ≤ O.n, ∀ i, (O.states k i).kind ≠ .terminal →
      P.c_ell ≤ (O.states k i).ℓ ∧ (O.states k i).ℓ ≤ P.C_ell := by
  intro k
  induction k with
  | zero =>
    intro _ i hi
    rw [O.init] at hi ⊢
    exact hleg.ell_bounds i (by simp [GlobalStageState.activeSet, hi])
  | succ k ih =>
    intro hk i hi
    rcases O.ell_step k hk i hi with h | h
    · rw [h]; exact ih (by omega) i (O.nonterm_prev hk hi)
    · exact h

theorem a_inv (O : SweepOutcome P H Bf η s st_in) (hbuf : BufferedLegal P H Bf s η st_in) :
    ∀ k ≤ O.n, ∀ i, (O.states k i).kind ≠ .terminal →
      |(O.states k i).a| ≤ Bf.M_aux (s + 1) := by
  intro k
  induction k with
  | zero =>
    intro _ i hi
    rw [O.init] at hi ⊢
    exact (hbuf.a_buf i (by simp [GlobalStageState.activeSet, hi])).trans (Bf.mono_M_aux s)
  | succ k ih =>
    intro hk i hi
    rcases O.a_step k hk i hi with h | h
    · rw [h]; exact ih (by omega) i (O.nonterm_prev hk hi)
    · exact h

theorem fresh_persist (O : SweepOutcome P H Bf η s st_in) (i : Torus3D H.L) (k₀ : ℕ)
    (h₀ : (O.states k₀ i).kind = .coupled → FreshReport P H η s i (O.states k₀ i).a) :
    ∀ j, k₀ + j ≤ O.n → (O.states (k₀ + j) i).kind = .coupled →
      FreshReport P H η s i (O.states (k₀ + j) i).a := by
  intro j
  induction j with
  | zero => intro _ h; exact h₀ h
  | succ j ih =>
    intro hj hc
    rw [← Nat.add_assoc] at hj hc ⊢
    have hk : k₀ + j < O.n := by omega
    obtain ⟨hprev, hor⟩ := O.coupled_step (k₀ + j) hk i hc
    rcases hor with ha | ha
    · rw [ha]; exact ih (by omega) hprev
    · exact ha

theorem fresh_end (O : SweepOutcome P H Bf η s st_in) (i : Torus3D H.L)
    (hc : (O.states O.n i).kind = .coupled) : FreshReport P H η s i (O.states O.n i).a := by
  obtain ⟨k, hk, hfresh⟩ := O.coverage i hc
  have := O.fresh_persist i (k + 1) hfresh (O.n - (k + 1)) (by omega)
  rw [show k + 1 + (O.n - (k + 1)) = O.n by omega] at this
  exact this hc

/-- **Group B from a sweep outcome** (tile-order induction): every per-site combinatorial
hypothesis of `prelimSweep_and_firstReset_legal` holds for any post-sweep state whose sites are
the final configuration of the outcome, at clock `t_{s+1}`. -/
theorem local_of_outcome (O : SweepOutcome P H Bf η s st_in)
    (hbuf : BufferedLegal P H Bf s η st_in) (st_sweep : GlobalStageState H.L)
    (hsite : st_sweep.site = O.states O.n) (hstage : st_sweep.stage = s + 1)
    (ht : st_sweep.t = H.clock (s + 1)) :
    PreResetLocal P H η st_sweep where
  hterm := fun i hi => by
    simp only [GlobalStageState.terminalSet, Finset.mem_filter, Finset.mem_univ, true_and,
      hsite] at hi
    rw [hsite]; exact O.term_inv hbuf.legal O.n le_rfl i hi
  hcoupled := fun i _ hc => by
    rw [hsite] at hc ⊢; rw [ht]; exact (O.fresh_end i hc).1
  hend := fun hm hpend i hi => by
    have hm' : s + 1 = H.m := by rw [← hstage, hm]
    simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and,
      hsite] at hi
    have hcoup : (O.states O.n i).kind = .coupled := by
      cases hk : (O.states O.n i).kind with
      | coupled => rfl
      | terminal => exact absurd hk hi
      | auxiliary =>
        exfalso
        have hp := O.aux_pending hm' i hk
        have hmem : i ∈ st_sweep.pendingSet := by
          simp only [GlobalStageState.pendingSet, Finset.mem_filter, Finset.mem_univ, true_and,
            hsite]
          exact ⟨hi, hp⟩
        rw [hpend] at hmem; exact Finset.notMem_empty i hmem
    rw [hsite]; exact ⟨hcoup, (O.fresh_end i hcoup).2 hm'⟩
  hell := fun i hi => by
    simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and,
      hsite] at hi
    rw [hsite]; exact O.ell_inv hbuf.legal O.n le_rfl i hi
  ha := fun i hi => by
    simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and,
      hsite] at hi
    rw [hsite]; exact (O.a_inv hbuf O.n le_rfl i hi).trans (Bf.hM_aux (s + 1))

/-- Buffered version of the `a` bound at the post-sweep state (input for `a_buf` at `s + 1`;
`updateActiveR` keeps `a`). -/
theorem a_buf_of_outcome (O : SweepOutcome P H Bf η s st_in)
    (hbuf : BufferedLegal P H Bf s η st_in) (st_sweep : GlobalStageState H.L)
    (hsite : st_sweep.site = O.states O.n) :
    ∀ i ∈ st_sweep.activeSet, |(st_sweep.site i).a| ≤ Bf.M_aux (s + 1) := fun i hi => by
  simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and,
    hsite] at hi
  rw [hsite]; exact O.a_inv hbuf O.n le_rfl i hi

end SweepOutcome

/-- **Main reduction.** A buffered legal entering state, a sweep outcome whose final sites are
those of `st_sweep`, and the analytic bundle give the legal first-reset state. -/
theorem legal_reset_of_outcome (P : ScaleParams) (H : HorizonConfig P) (Bf : StageBuffers P H)
    (η : Torus3D H.L → Bool) {s : ℕ} (hs_lt : s < H.m) (st_in : GlobalStageState H.L)
    (hbuf : BufferedLegal P H Bf s η st_in) (O : SweepOutcome P H Bf η s st_in)
    (st_sweep : GlobalStageState H.L) (hsite : st_sweep.site = O.states O.n)
    (z₁ rStored₁ : {i // i ∈ st_sweep.activeSet} → ℂ)
    (An : PreResetAnalytic P H s st_sweep z₁ rStored₁) :
    (updateActiveR st_sweep (fun i => (st_sweep.site i.1).rExact + z₁ i) rStored₁).stage = s + 1 ∧
      LegalStageBoundary P H η
        (updateActiveR st_sweep (fun i => (st_sweep.site i.1).rExact + z₁ i) rStored₁) :=
  legal_of_local_analytic P H η hs_lt st_in hbuf.legal hbuf.stage_eq st_sweep z₁ rStored₁
    (O.local_of_outcome hbuf st_sweep hsite An.hstage_sw An.ht_sw) An

end

end Anderson3D.GapALegal
