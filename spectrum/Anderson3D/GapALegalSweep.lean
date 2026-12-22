import Anderson3D.GapALegalNext

/-!
# Part A: wiring the global sweep estimates into the `PreResetAnalytic` fields

The sweep lemmas of `SweepAndReset` / `SweepAndCommit` (`sweep_endpoint_comparison_form_A`,
`full_sweep_shifted_mobius_contraction`, `SweepCommit.sweep_scalar_accumulation`) are global
statements whose hypotheses are the decompositions of the sweep. This file feeds their
conclusions into the exact shape of the fields of `PreResetAnalytic` on the post-sweep state
`st_sw`:

* `broad_sharp_pre_of_endpoint`: `hbroad_pre`, `hsharp_pre`, `hDsharp_nn` with
  `c_broad_pre = (1+ε_L)⁻¹ c_broad`, `C_broad_pre = (1-ε_L)⁻¹ C_broad`,
  `D_sharp_pre = (1-ε_L)⁻¹ (1+ε_p) (1-ε_M)⁻¹ (1 + q t^k)`, `C_sharp_pre = (1-ε_L)⁻¹ C_sharp`, from
  the two-port relation `hX_rel` between `st_sw.activeDirichlet` and the entering state.
* `shifted_pre_of_mobius`: `hB_pre` with
  `ρ_pre = ρ_T - w(1-ρ_T)(2ρ_T-1)/(1+w-2wρ_T) + ε/2`, from the endpoint decomposition
  `K_sw = q T (1 - w T)⁻¹ + E_tot`.
* `fourth_pre_of_accumulation` and `spatial_pre_of_accumulation`: `hH_in` and `hsp_pre` from the
  per-row tile-sum decomposition with per-tile allowances (`ordinary_tile_success_post_bounds`
  gives the inner allowances; the outer ones are twice those).

The decomposition hypotheses (`hX_rel`, `hdecomp`, `hrow`) are analytic statements
about the sweep. They are explicit inputs here.
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset
open AndersonTools

noncomputable section

/-- **Broad and sharp pre-reset forms from the endpoint two-port comparison.** -/
theorem broad_sharp_pre_of_endpoint (P : ScaleParams) (H : HorizonConfig P)
    (st_in st_sw : GlobalStageState H.L) (hS_sub : st_sw.activeSet ⊆ st_in.activeSet)
    (ht' : st_sw.t = P.q * st_in.t) (ht0' : st_sw.t0 = st_in.t0) {ε_L ε_M ε_p : ℝ}
    (ht0 : 0 < st_in.t) (ht0_nn : 0 ≤ st_in.t0) (hεL0 : 0 ≤ ε_L) (hεL1 : ε_L < 1 / 2)
    (hεM0 : 0 ≤ ε_M) (hεM1 : ε_M < 1 / 2) (hεp0 : 0 ≤ ε_p)
    (hp_pos : ∀ i ∈ st_in.activeSet, 0 < st_in.siteP i)
    (hFsym : ∀ i j, st_in.activeF i j = st_in.activeF j i)
    (hM_lo : ∀ i : {i // i ∈ st_in.activeSet},
      (1 - ε_M) * (st_in.siteP i.1) ^ 2 ≤ st_in.siteP i.1 * ∑ j, st_in.activeF i j * st_in.siteP j.1)
    (hM_hi : ∀ i : {i // i ∈ st_in.activeSet},
      st_in.siteP i.1 * ∑ j, st_in.activeF i j * st_in.siteP j.1 ≤ (1 + ε_M) * (st_in.siteP i.1) ^ 2)
    (hp_out_rel : ∀ i : {i // i ∈ st_sw.activeSet},
      (st_in.siteP i.1)⁻¹ ^ 2 ≤ (1 + ε_p) * (st_sw.siteP i.1)⁻¹ ^ 2)
    (hbroad_in : ∀ z : {i // i ∈ st_in.activeSet} → ℂ, (∑ i, z i = 0) →
      P.c_broad * (Traces.vecNormSq z + st_in.t0 * st_in.t * TrialUpdates.torusInvLap H.L (st_in.zeroPadActive z)) ≤ st_in.activeInvForm z ∧
      st_in.activeInvForm z ≤ P.C_broad * (Traces.vecNormSq z + st_in.t0 * st_in.t * TrialUpdates.torusInvLap H.L (st_in.zeroPadActive z)))
    (hsharp_in : ∀ z : {i // i ∈ st_in.activeSet} → ℂ, (∑ i, z i = 0) → st_in.activeInvForm z ≤
      (1 + st_in.t ^ Freedman.kPar) * (∑ i : {i // i ∈ st_in.activeSet}, (st_in.siteP i.1)⁻¹ ^ 2 * ‖z i‖ ^ 2) +
        P.C_sharp * st_in.t * TrialUpdates.torusInvLap H.L (st_in.zeroPadActive z))
    (hX_rel : ∀ z : {i // i ∈ st_sw.activeSet} → ℂ, (∑ i, z i = 0) →
      let zA : {i // i ∈ st_in.activeSet} → ℂ := fun i => if hi : i.1 ∈ st_sw.activeSet then z ⟨i.1, hi⟩ else 0
      (1 + ε_L)⁻¹ * (P.q * SweepCommit.dualForm (twoPortDirichlet P.w P.q (fun i => st_in.siteP i.1) st_in.activeF) (Sum.elim 0 zA)) ≤
          st_sw.activeInvForm z ∧
        st_sw.activeInvForm z ≤
          (1 - ε_L)⁻¹ * (P.q * SweepCommit.dualForm (twoPortDirichlet P.w P.q (fun i => st_in.siteP i.1) st_in.activeF) (Sum.elim 0 zA)))
    (hM_broad_lo : ∀ i ∈ st_in.activeSet, P.c_broad ≤ ((1 + ε_M) * (st_in.siteP i) ^ 2)⁻¹)
    (hM_broad_hi : ∀ i ∈ st_in.activeSet, ((1 - ε_M) * (st_in.siteP i) ^ 2)⁻¹ ≤ P.C_broad) :
    (∀ u : {x // x ∈ st_sw.activeSet} → ℂ, (∑ i, u i = 0) →
      ((1 + ε_L)⁻¹ * P.c_broad) * (Traces.vecNormSq u + st_sw.t0 * st_sw.t * TrialUpdates.torusInvLap H.L (st_sw.zeroPadActive u)) ≤ st_sw.activeInvForm u ∧
      st_sw.activeInvForm u ≤ ((1 - ε_L)⁻¹ * P.C_broad) * (Traces.vecNormSq u + st_sw.t0 * st_sw.t * TrialUpdates.torusInvLap H.L (st_sw.zeroPadActive u))) ∧
    (∀ u : {x // x ∈ st_sw.activeSet} → ℂ, (∑ i, u i = 0) →
      st_sw.activeInvForm u ≤
        ((1 - ε_L)⁻¹ * (1 + ε_p) * ((1 - ε_M)⁻¹ * (1 + P.q * st_in.t ^ Freedman.kPar))) *
            (∑ i : {x // x ∈ st_sw.activeSet}, (st_sw.siteP i.1)⁻¹ ^ 2 * ‖u i‖ ^ 2) +
          ((1 - ε_L)⁻¹ * P.C_sharp) * st_sw.t * TrialUpdates.torusInvLap H.L (st_sw.zeroPadActive u)) ∧
    0 ≤ (1 - ε_L)⁻¹ * (1 + ε_p) * ((1 - ε_M)⁻¹ * (1 + P.q * st_in.t ^ Freedman.kPar)) := by
  have hres := sweep_endpoint_comparison_form_A (L := H.L) P H st_in hS_sub st_sw.activeDirichlet
    (fun i => st_sw.siteP i.1) ht0 ht0_nn hεL0 hεL1 hεM0 hεM1 hεp0 hp_pos hFsym hM_lo hM_hi
    hp_out_rel hbroad_in hsharp_in hX_rel hM_broad_lo hM_broad_hi
  have hpad : ∀ u : {x // x ∈ st_sw.activeSet} → ℂ,
      st_sw.zeroPadActive u = fun x => if hx : x ∈ st_sw.activeSet then u ⟨x, hx⟩ else 0 :=
    fun u => rfl
  refine ⟨fun u hu => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨h1, h2, -⟩ := hres u hu
    rw [hpad, ht', ht0']
    exact ⟨(le_of_eq (by ring)).trans h1, h2.trans (le_of_eq (by ring))⟩
  · obtain ⟨-, -, h3⟩ := hres u hu
    rw [hpad, ht']
    exact h3.trans (le_of_eq (by ring))
  · have h1 : 0 ≤ (1 - ε_L)⁻¹ := inv_nonneg.2 (by linarith)
    have h2 : 0 ≤ (1 - ε_M)⁻¹ := inv_nonneg.2 (by linarith)
    have h3 : 0 ≤ 1 + P.q * st_in.t ^ Freedman.kPar :=
      add_nonneg zero_le_one (mul_nonneg P.hq0.le (Real.rpow_nonneg ht0.le _))
    have h4 : 0 ≤ 1 + ε_p := by linarith
    positivity

/-- **Shifted contraction of the pre-reset state from the endpoint Möbius decomposition.** If the
post-sweep active kernel is `q T (1 - w T)⁻¹ + E_tot`, with `T` the (compressed) entering
kernel having shifted cap `ρ_T` and `‖E_tot‖ ≤ ε`, then `hB_pre` holds with the improved
`ρ_pre`. -/
theorem shifted_pre_of_mobius (P : ScaleParams) {L : ℕ} [NeZero L] (st_sw : GlobalStageState L)
    (T E_tot : Matrix {i // i ∈ st_sw.activeSet} {i // i ∈ st_sw.activeSet} ℂ) {ρ_T ε : ℝ}
    (hw_half : P.w ≤ 1 / 2) (hρhalf : 1 / 2 < ρ_T) (hρ1 : ρ_T < 1)
    (hBT : Traces.OpNormLe (((1 : ℂ) / 2) • (1 + T)) ρ_T) (hE : Traces.OpNormLe E_tot ε)
    (hdecomp : ∀ Pm : Matrix {i // i ∈ st_sw.activeSet} {i // i ∈ st_sw.activeSet} ℂ,
      (1 - (P.w : ℂ) • T) * Pm = 1 → st_sw.activeK = (P.q : ℂ) • T * Pm + E_tot) :
    Traces.OpNormLe (((1 : ℂ) / 2) • (1 + st_sw.activeK))
      (ρ_T - P.w * (1 - ρ_T) * (2 * ρ_T - 1) / (1 + P.w - 2 * P.w * ρ_T) + ε / 2) := by
  obtain ⟨Pm, hPm, -, hB⟩ := full_sweep_shifted_mobius_contraction T E_tot P.hw_pos hw_half P.hwq
    hρhalf hρ1 hBT hE
  rw [hdecomp Pm hPm]; exact hB

/-- The Möbius endpoint gain is strictly positive: `ρ_pre < ρ_T + ε/2`. -/
lemma mobius_gain_pos (P : ScaleParams) {ρ_T : ℝ} (hw_half : P.w ≤ 1 / 2) (hρhalf : 1 / 2 < ρ_T)
    (hρ1 : ρ_T < 1) : 0 < P.w * (1 - ρ_T) * (2 * ρ_T - 1) / (1 + P.w - 2 * P.w * ρ_T) := by
  have hw := P.hw_pos
  have hden : 0 < 1 + P.w - 2 * P.w * ρ_T := by nlinarith
  apply div_pos _ hden
  have h1 : 0 < 1 - ρ_T := by linarith
  have h2 : 0 < 2 * ρ_T - 1 := by linarith
  positivity

/-- **Fourth-sum cap of the pre-reset state from the per-row tile accumulation**
(via `SweepCommit.sweep_scalar_accumulation`). -/
theorem fourth_pre_of_accumulation {L : ℕ} [NeZero L] (st_sw : GlobalStageState L) {ι : Type*}
    (near : {i // i ∈ st_sw.activeSet} → Finset ι) (contrib : ι → ℝ) (x₀ : {i // i ∈ st_sw.activeSet} → ℝ)
    {X₀ M_ov δ_loc δ_conv δ_tail : ℝ} (hδ : 0 ≤ δ_loc)
    (hcard : ∀ i, ((near i).card : ℝ) ≤ M_ov) (hloc : ∀ i, ∀ a ∈ near i, contrib a ≤ δ_loc)
    (hx₀ : ∀ i, x₀ i ≤ X₀)
    (hrow : ∀ i, st_sw.activeRowFourthSum i ≤ x₀ i + (∑ a ∈ near i, contrib a) + δ_conv + δ_tail) :
    ∀ i : {x // x ∈ st_sw.activeSet}, st_sw.activeRowFourthSum i ≤ X₀ + M_ov * δ_loc + δ_conv + δ_tail :=
  fun i => by
    have := SweepCommit.sweep_scalar_accumulation (near i) contrib (hcard i) hδ (hloc i) (hrow i)
    linarith [hx₀ i]

/-- **Spatial decay of the pre-reset state from the per-pair weighted tile accumulation**
(weighted pairs). -/
theorem spatial_pre_of_accumulation {L : ℕ} [NeZero L] (st_sw : GlobalStageState L) {ι : Type*}
    (near : Torus3D L → Torus3D L → Finset ι) (contrib : ι → ℝ) {C_in M_ov δ_loc δ_conv δ_tail : ℝ}
    (hδ : 0 ≤ δ_loc) (hcard : ∀ i j, ((near i j).card : ℝ) ≤ M_ov)
    (hloc : ∀ i j, ∀ a ∈ near i j, contrib a ≤ δ_loc)
    (hrow : ∀ i ∈ st_sw.activeSet, ∀ j ∈ st_sw.activeSet, i ≠ j →
      (1 + (ResetGeom.torusLinfDist L i j : ℝ)) ^ Freedman.betaPar * st_sw.activeOffDiagWnorm i j ≤
        C_in + (∑ a ∈ near i j, contrib a) + δ_conv + δ_tail) :
    ∀ i ∈ st_sw.activeSet, ∀ j ∈ st_sw.activeSet, i ≠ j →
      st_sw.activeOffDiagWnorm i j ≤ (C_in + M_ov * δ_loc + δ_conv + δ_tail) *
        (1 + (ResetGeom.torusLinfDist L i j : ℝ)) ^ (-Freedman.betaPar) := by
  intro i hi j hj hij
  have h := SweepCommit.sweep_scalar_accumulation (near i j) contrib (hcard i j) hδ (hloc i j)
    (hrow i hi j hj hij)
  have hd : 0 < 1 + (ResetGeom.torusLinfDist L i j : ℝ) := by positivity
  have hpow : 0 < (1 + (ResetGeom.torusLinfDist L i j : ℝ)) ^ Freedman.betaPar :=
    Real.rpow_pos_of_pos hd _
  rw [Real.rpow_neg hd.le, ← div_eq_mul_inv, le_div_iff₀ hpow, mul_comm]
  exact h

end

end Anderson3D.GapALegal

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset

noncomputable section

/-- Real energies where the terminal block of `st` (which uses only the terminal set and the
terminal values, not `st.E`) is singular: the real roots of its characteristic polynomial. -/
def termPoles {L : ℕ} [NeZero L] (st : GlobalStageState L) : Finset ℝ :=
  (ResetGeom.polyRe (ResetGeom.energyPolyMat
    (Matrix.of fun i j : {x // x ∈ st.terminalSet} =>
      ((torusNegAdjReal L i.1 j.1 + if i = j then (st.site i.1).a else 0 : ℝ) : ℂ))).det).roots.toFinset

/-- **`hTT_sw` off the terminal poles.** At most `|terminalSet|` energies are poles, and away
from them the terminal block is invertible. A sweep execution discharges `hTT_sw` by adding
`termPoles` of its (cell-constant) terminal data to the sweep cuts. -/
theorem termBlock_isUnit_off_poles {L : ℕ} [NeZero L] (st : GlobalStageState L) :
    (termPoles st).card ≤ st.terminalSet.card ∧
      (st.E ∉ termPoles st → IsUnit (termBlockReal st).det) := by
  obtain ⟨hcard, hunit⟩ := card_termBlock_poles_le st.terminalSet (fun i => (st.site i).a)
  exact ⟨hcard, fun hE => by
    have := hunit st.E hE
    have heq : termBlockReal st = Matrix.of fun i j : {x // x ∈ st.terminalSet} =>
        torusNegAdjReal L i.1 j.1 + if i = j then (st.site i.1).a - st.E else 0 := by
      ext i j; rfl
    rw [heq]; exact this⟩

end

end Anderson3D.GapALegal

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset

noncomputable section

/-- Buffered legality at stage `s` is legality over the stage-`s` buffered parameters (so the
entering-state hypotheses `hbroad_in, hsharp_in, …` of the sweep lemmas can be used with the
buffered constants `Bf.·(s)`, e.g. `broad_sharp_pre_of_endpoint (bufP Bf hO s) (bufH H hO s)`). -/
theorem legal_bufP_of_buffered {P : ScaleParams} {H : HorizonConfig P} {Bf : StageBuffers P H}
    (hO : StageBuffersOrd Bf) {s : ℕ} {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}
    (hb : BufferedLegal P H Bf s η st) :
    LegalStageBoundary (bufP Bf hO s) (bufH H hO s) η st :=
  let h := hb.legal
  { stage_le := h.stage_le
    t_eq := h.t_eq
    t0_eq := h.t0_eq
    E_mem := h.E_mem
    term_true := h.term_true
    coupled_cons := h.coupled_cons
    endpoint_clean := h.endpoint_clean
    inv_right := h.inv_right
    inv_left := h.inv_left
    exact_reset := h.exact_reset
    stored_prec := h.stored_prec
    r_bounds := hb.r_buf
    A_bounds := fun i hi => ⟨(hb.A_buf i hi).1, (hb.A_buf i hi).2.1, (h.A_bounds i hi).2.2⟩
    ell_bounds := h.ell_bounds
    a_bound := hb.a_buf
    kappa_bounds := hb.kappa_buf
    shifted_cap := h.shifted_cap
    fourth_cap := h.fourth_cap
    spatial_decay := hb.spatial_buf
    form_broad := hb.broad_buf
    form_sharp := h.form_sharp
    collapsed_metric := h.collapsed_metric
    active_frac := h.active_frac }

end

end Anderson3D.GapALegal

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset

noncomputable section

/-- **`hGdiag` from the lag bound.** Since `U = A G_ii - r` (coupled) and `U = ℓ G_ii - r/ℓ`
(auxiliary, where `A = ℓ`), a lag bound `‖U_i‖ ≤ M_U` together with `A_min ≤ ‖A_i‖` and
`‖r_i‖ ≤ C_r` bounds the diagonal Green entries uniformly. -/
theorem hGdiag_of_lag {L : ℕ} [NeZero L] (st : GlobalStageState L) {A_min C_r M_U : ℝ}
    (hAmin : 0 < A_min) (hCr : 0 ≤ C_r)
    (hA : ∀ i ∈ st.activeSet, A_min ≤ ‖st.siteA i‖)
    (hr : ∀ i ∈ st.activeSet, ‖(st.site i).rExact‖ ≤ C_r)
    (hU : ∀ i ∈ st.activeSet, ‖st.siteU i‖ ≤ M_U) :
    ∀ i ∈ st.activeSet, ‖st.fullRes i i‖ ≤ (M_U + C_r / A_min + C_r) / A_min := by
  intro i hi
  have hAi := hA i hi; have hri := hr i hi; have hUi := hU i hi
  have hApos : 0 < ‖st.siteA i‖ := lt_of_lt_of_le hAmin hAi
  have hCrA : 0 ≤ C_r / A_min := div_nonneg hCr hAmin.le
  by_cases hc : (st.site i).kind = .coupled
  · have hAeq : st.siteA i = AndersonTools.Replay.A_coupled (st.site i).a st.t (st.site i).rExact := by
      simp [GlobalStageState.siteA, hc]
    have hUeq : st.siteU i = st.siteA i * st.fullRes i i - (st.site i).rExact := by
      simp [GlobalStageState.siteU, hc, AndersonTools.Replay.U_coupled, hAeq]
    have hG : st.siteA i * st.fullRes i i = st.siteU i + (st.site i).rExact := by rw [hUeq]; ring
    have h1 : ‖st.siteA i‖ * ‖st.fullRes i i‖ ≤ M_U + C_r := by
      rw [← norm_mul, hG]; exact (norm_add_le _ _).trans (add_le_add hUi hri)
    have h2 : ‖st.fullRes i i‖ ≤ (M_U + C_r) / A_min := by
      rw [le_div_iff₀ hAmin]
      have := mul_le_mul_of_nonneg_right hAi (norm_nonneg (st.fullRes i i))
      linarith
    exact h2.trans (div_le_div_of_nonneg_right (by linarith) hAmin.le)
  · have hAeq : st.siteA i = ((st.site i).ℓ : ℂ) := by simp [GlobalStageState.siteA, hc]
    have hUeq : st.siteU i = ((st.site i).ℓ : ℂ) * st.fullRes i i - (st.site i).rExact / ((st.site i).ℓ : ℂ) := by
      simp [GlobalStageState.siteU, hc, AndersonTools.Replay.U_aux]
    have hℓnorm : ‖((st.site i).ℓ : ℂ)‖ = ‖st.siteA i‖ := by rw [hAeq]
    have hℓne : ((st.site i).ℓ : ℂ) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hℓnorm; linarith
    have hG : ((st.site i).ℓ : ℂ) * st.fullRes i i = st.siteU i + (st.site i).rExact / ((st.site i).ℓ : ℂ) := by
      rw [hUeq]; ring
    have hdiv : ‖(st.site i).rExact / ((st.site i).ℓ : ℂ)‖ ≤ C_r / A_min := by
      rw [norm_div, hℓnorm]
      exact div_le_div₀ hCr hri hAmin hAi
    have h1 : ‖st.siteA i‖ * ‖st.fullRes i i‖ ≤ M_U + C_r / A_min := by
      rw [← hℓnorm, ← norm_mul, hG]; exact (norm_add_le _ _).trans (add_le_add hUi hdiv)
    have h2 : ‖st.fullRes i i‖ ≤ (M_U + C_r / A_min) / A_min := by
      rw [le_div_iff₀ hAmin]
      have := mul_le_mul_of_nonneg_right hAi (norm_nonneg (st.fullRes i i))
      linarith
    exact h2.trans (div_le_div_of_nonneg_right (by linarith) hAmin.le)

/-- Per-step `r` facts for a `SweepOutcome`: each step leaves `r` untouched or puts it in the
box `[c, C]`, which contains the stage-`s` buffered box. -/
structure SweepOutcomeR {P : ScaleParams} {H : HorizonConfig P} {Bf : StageBuffers P H}
    {η : Torus3D H.L → Bool} {s : ℕ} {st_in : GlobalStageState H.L}
    (O : SweepOutcome P H Bf η s st_in) (c C : ℝ) : Prop where
  hc : c ≤ Bf.c_r s
  hC : Bf.C_r s ≤ C
  r_step : ∀ k < O.n, ∀ i, (O.states (k + 1) i).kind ≠ .terminal →
    (O.states (k + 1) i).rExact = (O.states k i).rExact ∨
      (c ≤ (O.states (k + 1) i).rExact.im ∧ (O.states (k + 1) i).rExact.im ≤ C ∧
        ‖(O.states (k + 1) i).rExact‖ ≤ C)

/-- **`hr_pre` from the sweep outcome** (tile-order induction), with `c_r_pre := c`,
`C_r_pre := C`. -/
theorem r_pre_of_outcome {P : ScaleParams} {H : HorizonConfig P} {Bf : StageBuffers P H}
    {η : Torus3D H.L → Bool} {s : ℕ} {st_in : GlobalStageState H.L}
    (O : SweepOutcome P H Bf η s st_in) {c C : ℝ} (hR : SweepOutcomeR O c C)
    (hbuf : BufferedLegal P H Bf s η st_in) (st_sw : GlobalStageState H.L)
    (hsite : st_sw.site = O.states O.n) :
    ∀ i ∈ st_sw.activeSet, c ≤ (st_sw.site i).rExact.im ∧ (st_sw.site i).rExact.im ≤ C ∧
      ‖(st_sw.site i).rExact‖ ≤ C := by
  have key : ∀ k ≤ O.n, ∀ i, (O.states k i).kind ≠ .terminal →
      c ≤ (O.states k i).rExact.im ∧ (O.states k i).rExact.im ≤ C ∧ ‖(O.states k i).rExact‖ ≤ C := by
    intro k
    induction k with
    | zero =>
      intro _ i hi
      rw [O.init] at hi ⊢
      obtain ⟨h1, h2, h3⟩ := hbuf.r_buf i (by simp [GlobalStageState.activeSet, hi])
      exact ⟨hR.hc.trans h1, h2.trans hR.hC, h3.trans hR.hC⟩
    | succ k ih =>
      intro hk i hi
      rcases hR.r_step k hk i hi with h | h
      · rw [h]; exact ih (by omega) i (O.nonterm_prev hk hi)
      · exact h
  intro i hi
  simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and,
    hsite] at hi
  rw [hsite]; exact key O.n le_rfl i hi

end

end Anderson3D.GapALegal

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState

noncomputable section

/-- **Lag bound from the per-row tile accumulation** (
the lag starts at `0` after the previous reset). Feeds `hGdiag_of_lag` and the reset solution. -/
theorem lag_of_accumulation {L : ℕ} [NeZero L] (st_sw : GlobalStageState L) {ι : Type*}
    (near : Torus3D L → Finset ι) (contrib : ι → ℝ) {M_ov δ_loc δ_conv δ_tail : ℝ}
    (hδ : 0 ≤ δ_loc) (hcard : ∀ i, ((near i).card : ℝ) ≤ M_ov)
    (hloc : ∀ i, ∀ a ∈ near i, contrib a ≤ δ_loc)
    (hrow : ∀ i ∈ st_sw.activeSet, ‖st_sw.siteU i‖ ≤ 0 + (∑ a ∈ near i, contrib a) + δ_conv + δ_tail) :
    ∀ i ∈ st_sw.activeSet, ‖st_sw.siteU i‖ ≤ M_ov * δ_loc + δ_conv + δ_tail := fun i hi => by
  have := SweepCommit.sweep_scalar_accumulation (near i) contrib (hcard i) hδ (hloc i) (hrow i hi)
  linarith

end

end Anderson3D.GapALegal

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState

noncomputable section

/-- **`hA_pre` from the coordinate bounds.** For coupled sites `A - 1 = 2 a r - t r²`, for
auxiliary sites `A = ℓ`. Hence `‖r‖ ≤ C_r`, `|a| ≤ M_a`, `ℓ ∈ [c_ell, C_ell]` give
`‖A - 1‖ ≤ δA := max (2 M_a C_r + t C_r²) (max (1 - c_ell) (C_ell - 1))`, and therefore
`1 - δA ≤ ‖A‖ ≤ 1 + δA`. -/
theorem A_pre_of_coords {L : ℕ} [NeZero L] (st : GlobalStageState L) {C_r M_a c_ell C_ell : ℝ}
    (ht : 0 ≤ st.t) (hr : ∀ i ∈ st.activeSet, ‖(st.site i).rExact‖ ≤ C_r)
    (ha : ∀ i ∈ st.activeSet, |(st.site i).a| ≤ M_a)
    (hell : ∀ i ∈ st.activeSet, c_ell ≤ (st.site i).ℓ ∧ (st.site i).ℓ ≤ C_ell) :
    let δA := max (2 * M_a * C_r + st.t * C_r ^ 2) (max (1 - c_ell) (C_ell - 1))
    ∀ i ∈ st.activeSet, ‖st.siteA i - 1‖ ≤ δA ∧ 1 - δA ≤ ‖st.siteA i‖ ∧ ‖st.siteA i‖ ≤ 1 + δA := by
  intro δA i hi
  have hA1 : ‖st.siteA i - 1‖ ≤ δA := by
    by_cases hc : (st.site i).kind = .coupled
    · have hAeq : st.siteA i - 1 = 2 * ((st.site i).a : ℂ) * (st.site i).rExact -
          (st.t : ℂ) * (st.site i).rExact ^ 2 := by
        simp only [GlobalStageState.siteA, hc, ↓reduceIte, AndersonTools.Replay.A_coupled]
        ring
      rw [hAeq]
      have hri := hr i hi; have hai := ha i hi
      have hCr : 0 ≤ C_r := (norm_nonneg _).trans hri
      have hMa : 0 ≤ M_a := (abs_nonneg _).trans hai
      calc ‖2 * ((st.site i).a : ℂ) * (st.site i).rExact - (st.t : ℂ) * (st.site i).rExact ^ 2‖
          ≤ ‖2 * ((st.site i).a : ℂ) * (st.site i).rExact‖ + ‖(st.t : ℂ) * (st.site i).rExact ^ 2‖ :=
            norm_sub_le _ _
        _ = 2 * |(st.site i).a| * ‖(st.site i).rExact‖ + st.t * ‖(st.site i).rExact‖ ^ 2 := by
            rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht]; norm_num
        _ ≤ 2 * M_a * C_r + st.t * C_r ^ 2 := by
            have h1 : |(st.site i).a| * ‖(st.site i).rExact‖ ≤ M_a * C_r :=
              mul_le_mul hai hri (norm_nonneg _) hMa
            have h2 : ‖(st.site i).rExact‖ ^ 2 ≤ C_r ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hri 2
            nlinarith [mul_le_mul_of_nonneg_left h2 ht]
        _ ≤ δA := le_max_left _ _
    · have hAeq : st.siteA i - 1 = (((st.site i).ℓ - 1 : ℝ) : ℂ) := by
        simp [GlobalStageState.siteA, hc]
      rw [hAeq, Complex.norm_real, Real.norm_eq_abs]
      have hl := hell i hi
      refine (abs_le.2 ⟨?_, ?_⟩).trans (le_max_right _ _)
      · have := le_max_left (1 - c_ell) (C_ell - 1); linarith
      · have := le_max_right (1 - c_ell) (C_ell - 1); linarith
  refine ⟨hA1, ?_, ?_⟩
  · have h1 := norm_sub_norm_le (1 : ℂ) (st.siteA i)
    have h2 : ‖(1 : ℂ) - st.siteA i‖ = ‖st.siteA i - 1‖ := norm_sub_rev _ _
    have h3 : ‖(1 : ℂ)‖ = 1 := norm_one
    linarith
  · have h1 := norm_sub_norm_le (st.siteA i) (1 : ℂ)
    have h3 : ‖(1 : ℂ)‖ = 1 := norm_one
    linarith

end

end Anderson3D.GapALegal
