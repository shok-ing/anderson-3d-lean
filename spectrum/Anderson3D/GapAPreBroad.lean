import Anderson3D.GapAPreRunK

/-!
# Part A, prefix legality: the two broad comparisons at a prefix

`broadN_prefix` (potential norm, at a good state) and `broadLocal_prefix` (local Gram matrix,
at every unstopped state) from the same comparisons at the entry of the trial. The constants grow by
an absolute amount only.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.GapA.Exec Anderson3D.GapAL Anderson3D.GapALegal
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l}

/-- Local energy of the ports, from the Gram matrix. -/
def gramE (T : TileConfig P H s l) (f : PortIdx T → ℂ) : ℝ :=
  (Traces.cInner f (localPortEnergyGram T.Q_0 (H.clock 0) T.t *ᵥ f)).re

/-- The broad comparison with the local Gram matrix. -/
def BroadG (T : TileConfig P H s l) (C : ℝ) (st : TileExecState P H T) : Prop :=
  ∀ f : PortIdx T → ℂ, portD T st f ≤ C * gramE T f

lemma gramE_nonneg (T : TileConfig P H s l) (f : PortIdx T → ℂ) : 0 ≤ gramE T f := by
  have h := (tile_local_energy_coercive T).1 f
  have h1 := Traces.vecNormSq_nonneg f
  unfold gramE; linarith

lemma tEnergy_nonneg (T : TileConfig P H s l) (f : PortIdx T → ℂ) (v : Torus3D H.L → ℂ) :
    0 ≤ tEnergy T f v :=
  splitEnergy_nonneg (portSite T) (tb_pos T) f v

lemma tpow_le_one (T : TileConfig P H s l) {y : ℝ} (hy : 0 ≤ y) : T.t ^ y ≤ 1 :=
  Real.rpow_le_one T.t_pos.le (H.clock_le_one s) hy

lemma raw_form {st : TileExecState P H T} {w : PortIdx T → PortIdx T → ℝ}
    (hw : ∀ a c, w c a = w a c) (h : rawL T st = lapC w) (f : PortIdx T → ℂ) :
    (Traces.cInner f (rawL T st *ᵥ f)).re = gForm w f := by
  rw [h, cInner_lapC hw, Complex.ofReal_re]; rfl

/-- **`BroadN` at a good state.** -/
theorem broadN_prefix {b st : TileExecState P H T} {C : ℝ} (h0 : BroadN T C b) (h : FormTel b st)
    (hg : LNGood T st) : BroadN T (C + 1) st := by
  obtain ⟨w, hw, hraw, hform⟩ := h
  intro f v
  have hRL : RawLap T st := ⟨by rw [hraw, lapC_isHermitian hw], by rw [hraw, lapC_one]⟩
  have h1 := (abs_le.mp (rawForm_le_of_good T hRL hg f v)).2
  rw [raw_form hw hraw] at h1
  have h2 := h0 f v
  have h3 := hform f
  have h4 := tEnergy_nonneg T f v
  have h5 := mul_le_mul_of_nonneg_right
    (tpow_le_one T (y := Freedman.aStarPar / 2) (by unfold Freedman.aStarPar Freedman.sPar; norm_num)) h4
  rw [← portD_eq] at h2 ⊢
  have h6 : (1 / 2 : ℝ) * T.t ^ (Freedman.aStarPar / 2) * tEnergy T f v ≤ tEnergy T f v := by
    nlinarith
  linarith

/-- **`hBroad_local` at an unstopped state.** -/
theorem broadG_prefix {b st : TileExecState P H T} {C : ℝ} (h0 : BroadG T C b) (h : FormTel b st)
    (hc : StopCaps st) : BroadG T (C + 1) st := by
  obtain ⟨w, hw, hraw, hform⟩ := h
  intro f
  let hM := (localPortEnergyGram_posDef_and_decomp T.Q_0 (H.clock_pos 0) T.t_pos).1
  have hδ : 0 ≤ (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg T.t_pos.le _)
  have hconj : rieszInvSqrt (localPortEnergyGram T.Q_0 (H.clock 0) T.t) hM * rawL T st *
      rieszInvSqrt (localPortEnergyGram T.Q_0 (H.clock 0) T.t) hM = st.recL := by
    unfold rawL
    dsimp only
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, rieszInvSqrt_mul_rieszSqrt _ hM, Matrix.one_mul,
      Matrix.mul_assoc, rieszSqrt_mul_rieszInvSqrt _ hM, Matrix.mul_one]
  have h1 := (abs_le.mp ((riesz_quadForm_and_bound _ (rawL T st) hM hδ).2
    (by rw [hconj]; exact hc.L) f)).2
  rw [raw_form hw hraw] at h1
  have h2 := h0 f
  have h3 := hform f
  have h4 := gramE_nonneg T f
  have h5 := mul_le_mul_of_nonneg_right
    (tpow_le_one T (y := Freedman.aStarPar / 2) (by unfold Freedman.aStarPar Freedman.sPar; norm_num)) h4
  have h6 : (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) * gramE T f ≤ gramE T f := by nlinarith
  have h7 : gForm w f ≤ (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) * gramE T f := h1
  linarith

/-- The field of the prestate condition. -/
lemma broadG_field {st : TileExecState P H T} {C C_pre : ℝ} (h : BroadG T C st) (hC : C ≤ C_pre)
    (f : PortIdx T → ℂ) : (1 / 2 : ℝ) * ∑ u : PortIdx T, ∑ v : PortIdx T,
      tilePortP T st u * tilePortP T st v * TrialUpdates.entryF (tilePortT T st) u v * ‖f u - f v‖ ^ 2 ≤
      C_pre * (Traces.cInner f (localPortEnergyGram T.Q_0 (H.clock 0) T.t *ᵥ f)).re :=
  (h f).trans (mul_le_mul_of_nonneg_right hC (gramE_nonneg T f))

lemma BroadN.mono {st : TileExecState P H T} {C C' : ℝ} (h : BroadN T C st) (hC : C ≤ C') :
    BroadN T C' st := fun f v =>
  (h f v).trans (mul_le_mul_of_nonneg_right hC (tEnergy_nonneg T f v))

end

end Anderson3D.OrdinaryTile.GapAPre
