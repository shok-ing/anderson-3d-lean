import Anderson3D.GapBIn16
import Anderson3D.GapCRowRun
import Anderson3D.FullAssemblyRepaired

/-!
# Part B inputs, section 17: one `σ`-threshold for the heat side

* `heatSigmaRun ha hab hb q hq_lo hq_lt1 Nc hNc B0` : a positive number which depends on the band, `q`,
  `Nc` and `B0` only.
* `HeatRunSmall P H B0` : all smallness conditions used by the `GapBIn` files and by the clearing rule,
  except the choice `BPar ≤ B0`, which is a condition on the constant `B0` and not on `σ`.
* `heatRunSmall_of_sigma` : they hold for every `σ ≤ heatSigmaRun` and every horizon; `heatRunSmall_band`
  is the same statement for `bandP`.
-/

namespace Anderson3D.GapBIn

open Set
open Anderson3D
open Anderson3D.StageState
open Anderson3D.Stage0Discharge
open Anderson3D.Multiscale
open Anderson3D.HeatExec
open Anderson3D.GapB

noncomputable section

/-- Entry threshold of the clock at the scale parameters `P`. -/
def heatEntryT (P : ScaleParams) : ℝ := Classical.choose (exists_heatEntry_thresh P)

lemma heatEntryT_spec (P : ScaleParams) : 0 < heatEntryT P ∧ heatEntryT P ≤ 1 / 4 ∧
    ∀ {t : ℝ}, 0 < t → t ≤ heatEntryT P → HeatEntryClockOK P t :=
  Classical.choose_spec (exists_heatEntry_thresh P)

/-- **Smallness conditions of the heat side.** -/
structure HeatRunSmall (P : ScaleParams) (H : HorizonConfig P) (B0 : ℕ) : Prop where
  lam : H.lam ≤ (heatConstsOf P B0).lamStar
  clock : H.clock 0 ≤ (heatConstsOf P B0).tStar
  quarter : H.clock 0 ≤ 1 / 4
  entry : ∀ s, HeatEntryClockOK P (H.clock s)

lemma HeatRunSmall.hok {P : ScaleParams} {H : HorizonConfig P} {B0 : ℕ} (h : HeatRunSmall P H B0) :
    ∀ s : Fin H.m, s.val + 1 ≤ H.J_clear → HeatEntryClockOK P (H.clock (s.val + 1)) :=
  fun s _ => h.entry (s.val + 1)

section Band

variable {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6)
    (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc)

/-- Reference parameters of the band. Their numeric constants do not depend on `σ`. -/
def heatRefP : ScaleParams :=
  mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc (refSigma a b) (refSigma_pos ha hab hb)
    (refSigma_lt ha hab hb)

/-- **One `σ`-threshold for the heat side.** -/
def heatSigmaRun (B0 : ℕ) : ℝ :=
  min (heatSigmaExec ha hab hb q hq_lo hq_lt1 Nc hNc B0 / 2)
    (Real.sqrt (heatEntryT (heatRefP ha hab hb q hq_lo hq_lt1 Nc hNc)) / 2)

lemma heatSigmaRun_pos (B0 : ℕ) : 0 < heatSigmaRun ha hab hb q hq_lo hq_lt1 Nc hNc B0 :=
  lt_min (half_pos (heatSigmaExec_pos ha hab hb q hq_lo hq_lt1 Nc hNc B0))
    (half_pos (Real.sqrt_pos.mpr (heatEntryT_spec _).1))

lemma heatSigmaRun_lt_exec (B0 : ℕ) : heatSigmaRun ha hab hb q hq_lo hq_lt1 Nc hNc B0 <
    heatSigmaExec ha hab hb q hq_lo hq_lt1 Nc hNc B0 :=
  (min_le_left _ _).trans_lt (half_lt_self (heatSigmaExec_pos ha hab hb q hq_lo hq_lt1 Nc hNc B0))

/-- **All smallness conditions below the threshold**, for every horizon. -/
theorem heatRunSmall_of_sigma (B0 : ℕ) (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b)
    (hσ : σ ≤ heatSigmaRun ha hab hb q hq_lo hq_lt1 Nc hNc B0)
    (H : HorizonConfig (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ_lt)) :
    HeatRunSmall _ H B0 := by
  have h1 := heat_small_of_sigma ha hab hb q hq_lo hq_lt1 Nc hNc B0 σ hσ0 hσ_lt
    (hσ.trans_lt (heatSigmaRun_lt_exec ha hab hb q hq_lo hq_lt1 Nc hNc B0)) H
  obtain ⟨h0, h4, hT⟩ := heatEntryT_spec (heatRefP ha hab hb q hq_lo hq_lt1 Nc hNc)
  have hcl : H.clock 0 ≤ heatEntryT (heatRefP ha hab hb q hq_lo hq_lt1 Nc hNc) :=
    GapC.clock_zero_le_of_sigma H h0.le (hσ.trans (min_le_right _ _))
  exact ⟨h1.1, h1.2, hcl.trans h4, fun s =>
    GapCRow.clockOK_congr (P₀ := heatRefP ha hab hb q hq_lo hq_lt1 Nc hNc)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (hT (H.clock_pos s) ((GapC.clock_le_zero H s).trans hcl))⟩

/-- The same for the parameters of the assembly. -/
theorem heatRunSmall_band (B0 : ℕ) (σ_exec σ : ℝ) (hσ0 : 0 < σ)
    (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
    (hσ : σ ≤ heatSigmaRun ha hab hb q hq_lo hq_lt1 Nc hNc B0)
    (H : HorizonConfig (FullAssemblyRepaired.bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)) :
    HeatRunSmall _ H B0 :=
  heatRunSmall_of_sigma ha hab hb q hq_lo hq_lt1 Nc hNc B0 σ hσ0 _ hσ H

end Band

end

end Anderson3D.GapBIn
