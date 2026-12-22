import Anderson3D.Buf0Core
import Anderson3D.GapCLegalNext
import Anderson3D.MasterRepair3FamRegular

/-!
# Stage-0 fact for the family run, and all budgets with the reset logarithm

* `logBudget`: `C t^α log(2/t) ≤ C (2^(α/2) · 2/α) t_s^(α/2)` for `t = t_s` and `t = t_{s+1}`.
* `AllRooms`: every room of stage `s` for one displacement bound `ε`.
* `multiscale_all_rooms`: with `π = Par.ofExp q (α/2)` and `σ ≤ finalSigma a b q α C Kc`, both reset
  displacements `C t^α log(2/t)` (at `t_s` or `t_{s+1}`) fit in every room at every stage, and
  `CoreSmall` holds. `finalSigma` depends on the band, `q`, `α`, `C`, `Kc` only.
* `multiscale_buf0_family`: the `hbuf0` input of the family master theorem.
-/

namespace Anderson3D.Buf0

open Anderson3D Anderson3D.StageState Anderson3D.GapALegal Anderson3D.GapCLegal
open Anderson3D.Stage0Discharge AndersonTools

noncomputable section

/-! ## 1. The logarithm of the reset bound -/

/-- Constant absorbing the logarithm: `2^(α/2) / (α/2)`. -/
def logConst (α : ℝ) : ℝ := 2 ^ (α / 2) / (α / 2)

lemma logConst_pos {α : ℝ} (hα : 0 < α) : 0 < logConst α := by unfold logConst; positivity

lemma clock_succ_le {P : ScaleParams} (H : HorizonConfig P) (s : ℕ) : H.clock (s + 1) ≤ H.clock s := by
  rw [H.clock_succ]; exact mul_le_of_le_one_left (H.clock_pos s).le P.hq_lt1.le

/-- `C t^α log(2/t) ≤ C · logConst α · t_s^(α/2)` for every `0 < t ≤ t_s`. -/
theorem logBudget {P : ScaleParams} (H : HorizonConfig P) {C α t : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (s : ℕ) (ht : 0 < t) (hts : t ≤ H.clock s) :
    C * (t ^ α * Real.log (2 / t)) ≤ C * logConst α * H.clock s ^ (α / 2) := by
  have h1 := rpow_mul_log_le (α := α) ht (by positivity : 0 < α / 2)
  rw [show α - α / 2 = α / 2 by ring] at h1
  have h2 := Real.rpow_le_rpow ht.le hts (by positivity : 0 ≤ α / 2)
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (logConst_pos hα).le)
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 hC

/-! ## 2. All rooms of a stage -/

/-- Every room of stage `s` for a displacement bound `ε`: the three transitions of the `r, A, κ, …`
buffers (and the spliced sweep family), and the two half-steps of the `κ⁻¹` clause (cost `4 ε`). -/
structure AllRooms (P : ScaleParams) (H : HorizonConfig P) (I : Incl P) (π : Par) (s : ℕ) (ε : ℝ) :
    Prop where
  sweep : RoomGE (Bf P H I π) s (BfMid P H I π) (s + 1) ε
  commit : RoomGE (BfMid P H I π) (s + 1) (Bf P H I π) (s + 1) ε
  noclear : RoomGE (Bf P H I π) s (Bf P H I π) (s + 1) ε
  splice : RoomGE (BfSplice P H I π s) s (BfSplice P H I π s) (s + 1) ε
  core_sweep : coreLo P π (2 * s + 1) ≤ coreLo P π (2 * s) - 4 * ε ∧
    coreHi P π (2 * s) + 4 * ε ≤ coreHi P π (2 * s + 1)
  core_commit : coreLo P π (2 * s + 2) ≤ coreLo P π (2 * s + 1) - 4 * ε ∧
    coreHi P π (2 * s + 1) + 4 * ε ≤ coreHi P π (2 * s + 2)

theorem AllRooms.mono {P : ScaleParams} {H : HorizonConfig P} {I : Incl P} {π : Par} {s : ℕ}
    {ε ε' : ℝ} (h : AllRooms P H I π s ε) (hε : ε' ≤ ε) : AllRooms P H I π s ε' where
  sweep := h.sweep.mono hε
  commit := h.commit.mono hε
  noclear := h.noclear.mono hε
  splice := h.splice.mono hε
  core_sweep := ⟨by linarith [h.core_sweep.1], by linarith [h.core_sweep.2]⟩
  core_commit := ⟨by linarith [h.core_commit.1], by linarith [h.core_commit.2]⟩

/-- General form: both disorder conditions give all rooms at every stage. -/
theorem allRooms_of_sigma {P : ScaleParams} (H : HorizonConfig P) (I : Incl P) (π : Par) {K α : ℝ}
    (hK : 0 ≤ K) (hα : 0 ≤ α) (hqρ : P.q ^ α ≤ π.ρ ^ 2)
    (h1 : K * (4 * P.σ ^ 2) ^ α ≤ (1 - π.τ) / 2 * (1 - π.ρ) * π.ρ * gapMin P)
    (h2 : 4 * K * (4 * P.σ ^ 2) ^ α ≤ π.τ / 2 * (1 - π.ρ) * π.ρ * gapMin P) (s : ℕ) :
    AllRooms P H I π s (K * H.clock s ^ α) := by
  obtain ⟨a1, a2, a3, a4⟩ := rooms_of_sigma H I π hK hα hqρ h1 s
  obtain ⟨b1, b2⟩ := core_rooms_of_sigma H π hK hα hqρ h2 s
  exact ⟨a1, a2, a3, a4, b1, b2⟩

/-- **Rooms with the logarithm, general parameters.** The ratio condition is `q^(α/2) ≤ ρ²`. -/
theorem allRooms_log {P : ScaleParams} (H : HorizonConfig P) (I : Incl P) (π : Par) {C α : ℝ}
    (hC : 0 ≤ C) (hα : 0 < α) (hqρ : P.q ^ (α / 2) ≤ π.ρ ^ 2)
    (h1 : C * logConst α * (4 * P.σ ^ 2) ^ (α / 2) ≤ (1 - π.τ) / 2 * (1 - π.ρ) * π.ρ * gapMin P)
    (h2 : 4 * (C * logConst α) * (4 * P.σ ^ 2) ^ (α / 2) ≤
      π.τ / 2 * (1 - π.ρ) * π.ρ * gapMin P)
    (s : ℕ) {t : ℝ} (ht : 0 < t) (hts : t ≤ H.clock s) :
    AllRooms P H I π s (C * (t ^ α * Real.log (2 / t))) :=
  (allRooms_of_sigma H I π (mul_nonneg hC (logConst_pos hα).le) (by positivity) hqρ h1 h2 s).mono
    (logBudget H hC hα s ht hts)

/-! ## 3. The multiscale parameters -/

section Multiscale

open Anderson3D.Multiscale

/-- Threshold for `CoreSmall`. -/
def coreSigma (a b Kc : ℝ) : ℝ :=
  1 / 4 * bandGap (bandDelta (bandU a b) (bandV a b)) / (2 * (2 * (4 * stage0MR) ^ 2 + Kc))

/-- **The disorder threshold.** Depends on the band, `q`, `α`, `C`, `Kc` only. -/
def finalSigma (a b q α C Kc : ℝ) : ℝ :=
  min (sigmaThresh a b q (α / 2) (8 * (C * logConst α))) (coreSigma a b Kc)

variable {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q)
  (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc) (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b)

include ha hab hb in
lemma coreSigma_pos {Kc : ℝ} (hKc : 0 ≤ Kc) : 0 < coreSigma a b Kc := by
  have huv := bandUV_spec ha hab hb
  have h := bandGap_pos (bandDelta_pos huv.1 huv.2.2.2.1)
  unfold coreSigma stage0MR; positivity

include ha hab hb hq_lo hq_lt1 in
theorem finalSigma_pos {α C Kc : ℝ} (hα : 0 < α) (hC : 0 < C) (hKc : 0 ≤ Kc) :
    0 < finalSigma a b q α C Kc :=
  lt_min (sigmaThresh_pos ha hab hb q hq_lo hq_lt1 (by positivity)
    (by have := logConst_pos hα; positivity)) (coreSigma_pos ha hab hb hKc)

/-- **All budgets of every stage, with the logarithm, from one threshold on `σ`.** The threshold is
uniform in the horizon, the stage and the color number. -/
theorem multiscale_all_rooms {α C Kc : ℝ} (hα : 0 < α) (hC : 0 < C) (hKc : 0 ≤ Kc)
    (hσ : σ ≤ finalSigma a b q α C Kc)
    (H : HorizonConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt)) :
    let I := multiscale_incl ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt
    let π := Par.ofExp q (α / 2) (by linarith) hq_lt1 (by positivity)
    CoreSmall (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt) π Kc ∧
    ∀ (s : ℕ) (t : ℝ), 0 < t → t ≤ H.clock s →
      AllRooms _ H I π s (C * (t ^ α * Real.log (2 / t))) := by
  intro I π
  have hα2 : 0 < α / 2 := by positivity
  have hL := logConst_pos hα
  have hCL : 0 < C * logConst α := mul_pos hC hL
  have hq0 : 0 < q := by linarith
  have h8 := sigThr_spec (by positivity : 0 < 8 * (C * logConst α))
    (sigmaThresh_R_pos ha hab hb q hq_lo hq_lt1 hα2) hα2 hσ0.le (hσ.trans (min_le_left _ _))
  have hX : 0 ≤ C * logConst α * (4 * σ ^ 2) ^ (α / 2) := by positivity
  refine ⟨?_, fun s t ht hts => allRooms_log H I π hC.le hα (Par.ofExp_sq q _ hq0 hq_lt1 hα2).ge
    ?_ ?_ s ht hts⟩
  · have hcs : σ ≤ coreSigma a b Kc := hσ.trans (min_le_right _ _)
    unfold coreSigma at hcs
    have hD : 0 < 2 * (2 * (4 * stage0MR) ^ 2 + Kc) := by unfold stage0MR; positivity
    rw [le_div_iff₀ hD] at hcs
    change (2 * (4 * stage0MR) ^ 2 + Kc) * (2 * σ) ≤
      1 / 2 / 2 * bandGap (bandDelta (bandU a b) (bandV a b))
    linarith
  · change C * logConst α * (4 * σ ^ 2) ^ (α / 2) ≤ (1 - 1 / 2) / 2 * (1 - q ^ (α / 2 / 2)) *
      q ^ (α / 2 / 2) * bandGap (bandDelta (bandU a b) (bandV a b))
    linarith
  · change 4 * (C * logConst α) * (4 * σ ^ 2) ^ (α / 2) ≤ 1 / 2 / 2 * (1 - q ^ (α / 2 / 2)) *
      q ^ (α / 2 / 2) * bandGap (bandDelta (bandU a b) (bandV a b))
    linarith

/-! ## 4. The stage-0 family fact -/

/-- The pointwise stage-boundary predicate of the two-level run. -/
def BufB (P : ScaleParams) (H : HorizonConfig P) (I : Incl P) (π : Par) (Sc : InstallScales) :
    ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop :=
  fun k η st => BufLegalM P H (Bf P H I π) Sc k η st ∧ CoreMain P π k st

/-- The pointwise predicate between the sweep and the commit. -/
def BufBMid (P : ScaleParams) (H : HorizonConfig P) (I : Incl P) (π : Par) (Sc : InstallScales) :
    ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L → Prop :=
  fun k η st => BufLegalMMid P H (BfMid P H I π) Sc k η st ∧ CoreMid P π k st

/-- `BufBMid k` implies `BufB k` (the `buf_noclear` field). -/
theorem BufBMid.toBufB {P : ScaleParams} {H : HorizonConfig P} (I : Incl P) (π : Par)
    (Sc : InstallScales) {k : ℕ} {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}
    (h : BufBMid P H I π Sc k η st) : BufB P H I π Sc k η st :=
  ⟨{ buf := bufferedLegal_of_nested (BfMid_nested_Bf P H I π k) h.1.buf
     met := h.1.met.mono (midIndex_sub_outIndex H k) (le_refl _) }, CoreMid.toMain I π h.2⟩

/-- **Stage-0 fact for the pointwise predicate.** -/
theorem bufB_zero {P : ScaleParams} {H : HorizonConfig P} (I : Incl P) (π : Par)
    (Sc : InstallScales) (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta P.u P.v))
    (η : Torus3D H.L → Bool) :
    MasterRepair2.BufIn P H (BufB P H I π Sc) 0 η
      (initStageState P H (startData P H I ht0)) (startData P H I ht0).initCuts :=
  fun _ hE _ => ⟨bufLegalM_zero Sc _ (init_buffered I ht0 π.main η hE), init_core I π ht0 hE⟩

variable (H : HorizonConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt))
  (ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b)))

/-- **The `hbuf0` input of the family master theorem** at `S0 = mkMultiscaleStartData …`. It needs
no condition on `σ` beyond `ht0`. -/
theorem multiscale_buf0_family {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
    {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
    (π : Par) (Sc : InstallScales) (ω : FullOmega H.L H.m PrivCoord PrivVal) :
    MasterRepair3.FamPred.regularOf
      (BufB _ H (multiscale_incl ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt) π Sc) 0 ω
      (initStageState _ H (mkMultiscaleStartData ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt H ht0))
      (mkMultiscaleStartData ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt H ht0).initCuts :=
  MasterRepair3.buf0_of_pointwise _ (fun η => bufB_zero _ π Sc ht0 η) ω

end Multiscale

end

end Anderson3D.Buf0
