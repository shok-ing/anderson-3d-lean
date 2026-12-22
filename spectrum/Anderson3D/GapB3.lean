import Anderson3D.GapB2

/-!
# Part B, section 3: Heat Contexts from Actual Stage States, Uniform Constants & Small Disorder

1. `heatConstsOf P B0` — the constant tuple used by `HeatExec.mkHeatEntryData`
   (`c_D = heatEntryCD P`, `C_in = heatEntryCin P`, `C_met = P.C_met`, `A_bound = heatEntryABound P`).
2. `heatCtxOfStates` — the concrete heat execution context of one input cell, built from the actual
   post-first-reset stage state family on that cell and an eligible small pending component
   (`mkHeatEntryData` + `mkHeatExecCtx`), with its constants / clock / horizon facts
   (`heatCtxOfStates_consts`), i.e. exactly the data required by `HeatTrialInputs.consts`.
3. `heatConstsAB a b B0` — the same tuple for `mkMultiscaleScaleParams`, independent of `σ`
   (`heatConstsOf_mkMultiscale`), and `heatSigmaExec a b B0 > 0` such that every
   `σ < heatSigmaExec` and every horizon satisfy the small-clock / small-`λ` conditions
   (`heat_small_of_sigma`).
4. `heatAnchorBound` — the heat-tree branch count at clock `t` and its `O((1 + z)²)` log bound
   (`log_heatAnchorBound_le`), the natural clearing-node `dagBound` for Part A.
-/

namespace Anderson3D.GapB

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open Filter MeasureTheory Set Topology
open Anderson3D
open Anderson3D.StageState
open Anderson3D.StageTrans
open Anderson3D.Stage0Discharge
open Anderson3D.AdaptiveHeat
open Anderson3D.HeatDynamics
open Anderson3D.HeatExec
open Anderson3D.ResetGeom
open Anderson3D.Multiscale
open AndersonTools
open AndersonTools.Freedman
open AndersonTools.Replay

noncomputable section

/-! ## 1. The heat constant tuple of `mkHeatEntryData` -/

/-- The constant tuple used by `HeatExec.mkHeatEntryData` at scale parameters `P` and cap `B0`. -/
def heatConstsOf (P : ScaleParams) (B0 : ℕ) : HeatConsts where
  c_D := heatEntryCD P
  C_in := heatEntryCin P
  C_met := P.C_met
  A_bound := heatEntryABound P
  B0 := B0
  hcD := heatEntryCD_pos P
  hCD := heatEntryCD_le_Cin P
  hCin := one_le_heatEntryCin P
  hCmet := P.hCmet_pos.le
  hA := one_le_heatEntryABound P

/-! ## 2. Heat contexts from the actual stage states -/

section FromStates

variable (P : ScaleParams) (H : HorizonConfig P) (η : Torus3D H.L → Bool)
    (st : ℝ → GlobalStageState H.L) (E_lo E_hi : ℝ) (hE_lt : E_lo < E_hi)
    (hE_sub : Set.Ioo E_lo E_hi ⊆ Set.Ioo P.u P.v)
    (s : ℕ) (hclear : s + 1 ≤ H.J_clear)
    (hstage : ∀ E ∈ Set.Ioo E_lo E_hi, (st E).stage = s + 1 ∧ (st E).E = E)
    (hsite_const : ∀ E₁ ∈ Set.Ioo E_lo E_hi, ∀ E₂ ∈ Set.Ioo E_lo E_hi, (st E₁).site = (st E₂).site)
    (hleg_all : ∀ E ∈ Set.Ioo E_lo E_hi, LegalStageBoundary P H η (st E))
    (hnonpend_coupled : ∀ E ∈ Set.Ioo E_lo E_hi, ∀ x ∈ (st E).activeSet,
      x ∉ (st E).pendingSet → ((st E).site x).kind = .coupled)
    (B0 : ℕ) (B : Finset (Torus3D H.L))
    (hB_mem : B ∈ eligibleSmallComponents (st ((E_lo + E_hi) / 2)) (clearingRConn (H.clock (s + 1))))
    (ht_ok : HeatEntryClockOK P (H.clock (s + 1)))

lemma mkHeatEntryData_matches :
    (heatConstsOf P B0).Matches (mkHeatEntryData P H η st E_lo E_hi hE_lt hE_sub s hclear hstage
      hsite_const hleg_all hnonpend_coupled B0 B hB_mem ht_ok) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma mkHeatEntryData_inp_t :
    (mkHeatEntryData P H η st E_lo E_hi hE_lt hE_sub s hclear hstage
      hsite_const hleg_all hnonpend_coupled B0 B hB_mem ht_ok).inp.t = H.clock (s + 1) := by
  have hEmid : (E_lo + E_hi) / 2 ∈ Set.Ioo E_lo E_hi := ⟨by linarith, by linarith⟩
  change (st ((E_lo + E_hi) / 2)).t = H.clock (s + 1)
  rw [(hleg_all _ hEmid).t_eq, (hstage _ hEmid).1]

lemma mkHeatEntryData_inp_lam :
    (mkHeatEntryData P H η st E_lo E_hi hE_lt hE_sub s hclear hstage
      hsite_const hleg_all hnonpend_coupled B0 B hB_mem ht_ok).inp.lam = H.lam := rfl

lemma mkHeatEntryData_inp_tf :
    (mkHeatEntryData P H η st E_lo E_hi hE_lt hE_sub s hclear hstage
      hsite_const hleg_all hnonpend_coupled B0 B hB_mem ht_ok).inp.t_f = H.clock H.m := rfl

lemma horizon_tf_lt_lam_sq : H.clock H.m < H.lam ^ 2 := by
  rw [H.lam_sq]
  unfold HorizonConfig.clock Replay.clockM
  have hpos : 0 < Replay.lambdaSq P.σ P.q H.m := by
    have := H.clock_pos 0
    unfold HorizonConfig.clock Replay.clockM at this
    simpa using this
  have hq : P.q ^ H.m < 1 := pow_lt_one₀ P.hq0.le P.hq_lt1 H.hm_pos.ne'
  nlinarith

/-- **Concrete heat execution context of one input cell, from the actual stage states.** -/
def heatCtxOfStates (hlam : H.lam ≤ (heatConstsOf P B0).lamStar)
    (hsmall : H.clock 0 ≤ (heatConstsOf P B0).tStar) : HeatExecCtx H.L :=
  mkHeatExecCtx (heatConstsOf P B0)
    (mkHeatEntryData P H η st E_lo E_hi hE_lt hE_sub s hclear hstage
      hsite_const hleg_all hnonpend_coupled B0 B hB_mem ht_ok)
    (mkHeatEntryData_matches P H η st E_lo E_hi hE_lt hE_sub s hclear hstage
      hsite_const hleg_all hnonpend_coupled B0 B hB_mem ht_ok)
    hlam
    (by
      rw [mkHeatEntryData_inp_t P H η st E_lo E_hi hE_lt hE_sub s hclear hstage
        hsite_const hleg_all hnonpend_coupled B0 B hB_mem ht_ok]
      exact (HeatTrialInputs.clock_succ_le_clock0 (H := H) s).trans hsmall)
    (horizon_tf_lt_lam_sq P H)

lemma heatCtxOfStates_D (hlam : H.lam ≤ (heatConstsOf P B0).lamStar)
    (hsmall : H.clock 0 ≤ (heatConstsOf P B0).tStar) :
    (heatCtxOfStates P H η st E_lo E_hi hE_lt hE_sub s hclear hstage hsite_const hleg_all
      hnonpend_coupled B0 B hB_mem ht_ok hlam hsmall).D =
    mkHeatEntryData P H η st E_lo E_hi hE_lt hE_sub s hclear hstage
      hsite_const hleg_all hnonpend_coupled B0 B hB_mem ht_ok :=
  mkHeatExecCtx_D _ _ _ _ _ _

/-- The context of `heatCtxOfStates` meets `HeatTrialInputs.consts` for `heatConstsOf P B0`. -/
theorem heatCtxOfStates_consts (hlam : H.lam ≤ (heatConstsOf P B0).lamStar)
    (hsmall : H.clock 0 ≤ (heatConstsOf P B0).tStar) :
    let ctx := heatCtxOfStates P H η st E_lo E_hi hE_lt hE_sub s hclear hstage hsite_const hleg_all
      hnonpend_coupled B0 B hB_mem ht_ok hlam hsmall
    (heatConstsOf P B0).Matches ctx.D ∧ ctx.D.inp.t = H.clock (s + 1) ∧ ctx.D.inp.lam = H.lam ∧
      ctx.D.inp.t_f = H.clock H.m := by
  intro ctx
  have hD : ctx.D = _ := heatCtxOfStates_D P H η st E_lo E_hi hE_lt hE_sub s hclear hstage
    hsite_const hleg_all hnonpend_coupled B0 B hB_mem ht_ok hlam hsmall
  rw [hD]
  exact ⟨mkHeatEntryData_matches P H η st E_lo E_hi hE_lt hE_sub s hclear hstage
      hsite_const hleg_all hnonpend_coupled B0 B hB_mem ht_ok,
    mkHeatEntryData_inp_t P H η st E_lo E_hi hE_lt hE_sub s hclear hstage
      hsite_const hleg_all hnonpend_coupled B0 B hB_mem ht_ok, rfl, rfl⟩

end FromStates

/-! ## 3. Uniformity in `σ` for the multiscale scale parameters -/

/-- Reference disorder used to name the `σ`-independent heat constant tuple. -/
def refSigma (a b : ℝ) : ℝ := stage0SigmaThresh a b / 2

lemma refSigma_pos {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) : 0 < refSigma a b :=
  half_pos (stage0SigmaThresh_pos ha hab hb)

lemma refSigma_lt {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) :
    refSigma a b < stage0SigmaThresh a b :=
  half_lt_self (stage0SigmaThresh_pos ha hab hb)

/-- The `σ`-independent heat constant tuple for `mkMultiscaleScaleParams` over the band `(a, b)`. -/
def heatConstsAB {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc) (B0 : ℕ) : HeatConsts :=
  heatConstsOf (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc (refSigma a b)
    (refSigma_pos ha hab hb) (refSigma_lt ha hab hb)) B0

lemma heatEntryCin_mkMultiscale {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b) :
    heatEntryCin (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt) =
      max 12 (24 + 2 * (4 * stage0MR)) := by
  have hσ6 := (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt).hσ6
  unfold heatEntryCin
  change max 12 (max (24 + 2 * (4 * stage0MR)) (σ + 1)) = max 12 (24 + 2 * (4 * stage0MR))
  have h : σ + 1 ≤ 24 + 2 * (4 * stage0MR) := by
    have : σ < 6 := hσ6
    unfold stage0MR; linarith
  rw [max_eq_left h]

/-- **Uniformity in `σ`**: the heat constants of `mkMultiscaleScaleParams` do not depend on `σ`. -/
theorem heatConstsOf_mkMultiscale {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b) (B0 : ℕ) :
    heatConstsOf (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt) B0 =
      heatConstsAB ha hab hb q hq_lo hq_lt1 Nc hNc B0 := by
  unfold heatConstsAB heatConstsOf
  congr 1
  rw [heatEntryCin_mkMultiscale, heatEntryCin_mkMultiscale]

/-- Uniform small-disorder threshold for the heat trials. -/
def heatSigmaExec {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc) (B0 : ℕ) : ℝ :=
  min ((heatConstsAB ha hab hb q hq_lo hq_lt1 Nc hNc B0).lamStar / 2)
    (Real.sqrt (heatConstsAB ha hab hb q hq_lo hq_lt1 Nc hNc B0).tStar / 2)

lemma heatSigmaExec_pos {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc) (B0 : ℕ) :
    0 < heatSigmaExec ha hab hb q hq_lo hq_lt1 Nc hNc B0 :=
  lt_min (half_pos (HeatConsts.lamStar_pos _))
    (half_pos (Real.sqrt_pos.mpr (HeatConsts.tStar_pos _)))

/-- **Small disorder ⇒ small clock and small `λ`** for every horizon. -/
theorem heat_small_of_sigma {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc) (B0 : ℕ)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b)
    (hσe : σ < heatSigmaExec ha hab hb q hq_lo hq_lt1 Nc hNc B0)
    (H : HorizonConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt)) :
    H.lam ≤ (heatConstsOf (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt) B0).lamStar ∧
    H.clock 0 ≤ (heatConstsOf (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt) B0).tStar := by
  rw [heatConstsOf_mkMultiscale]
  set K := heatConstsAB ha hab hb q hq_lo hq_lt1 Nc hNc B0
  have h1 : σ < K.lamStar / 2 := hσe.trans_le (min_le_left _ _)
  have h2 : σ < Real.sqrt K.tStar / 2 := hσe.trans_le (min_le_right _ _)
  have hlam := H.lam_le_two_sigma
  have hσP : (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt).σ = σ := rfl
  rw [hσP] at hlam
  refine ⟨by linarith, ?_⟩
  have hc0 : H.clock 0 = H.lam ^ 2 := by
    rw [H.lam_sq]; unfold HorizonConfig.clock Replay.clockM; simp
  have hlam_nn : 0 ≤ H.lam := Real.sqrt_nonneg _
  have hsq : H.lam ^ 2 ≤ (Real.sqrt K.tStar) ^ 2 := by
    have : H.lam ≤ Real.sqrt K.tStar := by linarith
    exact pow_le_pow_left₀ hlam_nn this 2
  rw [hc0]
  rwa [Real.sq_sqrt (HeatConsts.tStar_pos K).le] at hsq

/-! ## 4. Heat-tree branch count: the clearing-node `dagBound` -/

/-- Number of prescribed heat-tree branch addresses at clock `t`. -/
def heatAnchorBound (C_in t : ℝ) : ℕ :=
  (Nat.ceil (C_in * t ^ (-6040 : ℝ)) + 1) * (Nat.ceil (4 * t ^ (-80 : ℝ)) + 1) ^
    (Nat.ceil (4 * (1 + Replay.logClock t)) + 4)

lemma one_le_heatAnchorBound (C_in t : ℝ) : 1 ≤ heatAnchorBound C_in t := by
  unfold heatAnchorBound
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))

/-- **Clearing-node log bound**: `log (heatAnchorBound C_in t) ≤ C_cells (1 + z(t))²` for small `t`
(`AdaptiveHeat.heat_tree_schedule_and_address_count`). -/
theorem log_heatAnchorBound_le {C_in : ℝ} (hCin : 1 ≤ C_in) :
    ∃ C_cells t_tree : ℝ, 0 ≤ C_cells ∧ 0 < t_tree ∧
      ∀ t : ℝ, 0 < t → t ≤ t_tree →
        Real.log (heatAnchorBound C_in t : ℝ) ≤ C_cells * (1 + Replay.logClock t) ^ 2 := by
  obtain ⟨C_cells, t_tree, hC, htt, _, htree⟩ := heat_tree_schedule_and_address_count hCin
  refine ⟨C_cells, t_tree, hC, htt, fun t ht0 ht => ?_⟩
  have h := (htree t ht0 ht).2
  have hpos : (0 : ℝ) < (heatAnchorBound C_in t : ℝ) := by
    exact_mod_cast (one_le_heatAnchorBound C_in t)
  have h' : (heatAnchorBound C_in t : ℝ) ≤ Real.exp (C_cells * (1 + Replay.logClock t) ^ 2) := h
  calc Real.log (heatAnchorBound C_in t : ℝ)
      ≤ Real.log (Real.exp (C_cells * (1 + Replay.logClock t) ^ 2)) := Real.log_le_log hpos h'
    _ = C_cells * (1 + Replay.logClock t) ^ 2 := Real.log_exp _

end

end Anderson3D.GapB
