import Anderson3D.GapALegalAudit

/-!
# Part A: buffered stage-boundary invariant `BufferedLegal`

The buffered invariant that `Anderson3D.GapALegalAudit` shows to be necessary.
`LegalStageBoundary` uses fixed constants. The construction
keeps every coordinate in a compact set with a
*stage-dependent buffer*. The changes per stage (auxiliary drift `≤ C √(w t_j)`, reset moves
`O(t_j^{s/3})`, multiplicative losses in the broad and spatial constants) are summable. So the
allowed interval at stage `j` can widen with `j` and still lie inside the fixed one.

* `StageBuffers P H`: stage-indexed constants nested inside the fixed `ScaleParams` ones,
  widening with the stage.
* `BufferedLegal P H Bf s η st`, shaped as `Buf : ℕ → (Torus3D H.L → Bool) → GlobalStageState H.L
  → Prop`: `st.stage = s`, `LegalStageBoundary`, and the coordinate, spatial and broad-form bounds
  with the stage-`s` constants.
* `BufferedLegal.toLegal`: the projection.
* `aux_drift_buffered` and `reset_im_buffered`: the two elementary buffer-propagation steps behind
  the counterexamples of `GapALegalAudit`.
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset
open AndersonTools

noncomputable section

/-- Stage-indexed constants, each nested inside the fixed `ScaleParams` constant and
monotonically widening with the stage index. -/
structure StageBuffers (P : ScaleParams) (H : HorizonConfig P) where
  c_r : ℕ → ℝ
  C_r : ℕ → ℝ
  c_A : ℕ → ℝ
  C_A : ℕ → ℝ
  /-- bound on `‖A - 1‖` -/
  A1 : ℕ → ℝ
  M_aux : ℕ → ℝ
  c_κ : ℕ → ℝ
  C_κ : ℕ → ℝ
  C_sp : ℕ → ℝ
  c_broad : ℕ → ℝ
  C_broad : ℕ → ℝ
  hc_r : ∀ s, P.c_r ≤ c_r s
  hC_r : ∀ s, C_r s ≤ P.C_r
  hc_A : ∀ s, P.c_A ≤ c_A s
  hC_A : ∀ s, C_A s ≤ P.C_A
  hA1 : ∀ s, A1 s ≤ 1 / 3
  hM_aux : ∀ s, M_aux s ≤ P.M_aux
  hc_κ : ∀ s, P.c_κ ≤ c_κ s
  hC_κ : ∀ s, C_κ s ≤ P.C_κ
  hC_sp : ∀ s, C_sp s ≤ P.C_sp
  hc_broad : ∀ s, P.c_broad ≤ c_broad s
  hC_broad : ∀ s, C_broad s ≤ P.C_broad
  mono_c_r : ∀ s, c_r (s + 1) ≤ c_r s
  mono_C_r : ∀ s, C_r s ≤ C_r (s + 1)
  mono_c_A : ∀ s, c_A (s + 1) ≤ c_A s
  mono_C_A : ∀ s, C_A s ≤ C_A (s + 1)
  mono_A1 : ∀ s, A1 s ≤ A1 (s + 1)
  mono_M_aux : ∀ s, M_aux s ≤ M_aux (s + 1)
  mono_c_κ : ∀ s, c_κ (s + 1) ≤ c_κ s
  mono_C_κ : ∀ s, C_κ s ≤ C_κ (s + 1)
  mono_C_sp : ∀ s, C_sp s ≤ C_sp (s + 1)
  mono_c_broad : ∀ s, c_broad (s + 1) ≤ c_broad s
  mono_C_broad : ∀ s, C_broad s ≤ C_broad (s + 1)

/-- **Buffered legal stage boundary** at stage `s`: `LegalStageBoundary` plus the coordinate,
spatial and broad comparison bounds with the stage-`s` constants of `Bf`. -/
structure BufferedLegal (P : ScaleParams) (H : HorizonConfig P) (Bf : StageBuffers P H)
    (s : ℕ) (η : Torus3D H.L → Bool) (st : GlobalStageState H.L) : Prop where
  stage_eq : st.stage = s
  legal : LegalStageBoundary P H η st
  r_buf : ∀ i ∈ st.activeSet, Bf.c_r s ≤ (st.site i).rExact.im ∧
    (st.site i).rExact.im ≤ Bf.C_r s ∧ ‖(st.site i).rExact‖ ≤ Bf.C_r s
  A_buf : ∀ i ∈ st.activeSet, Bf.c_A s ≤ ‖st.siteA i‖ ∧ ‖st.siteA i‖ ≤ Bf.C_A s ∧
    ‖st.siteA i - 1‖ ≤ Bf.A1 s
  a_buf : ∀ i ∈ st.activeSet, |(st.site i).a| ≤ Bf.M_aux s
  kappa_buf : ∀ i ∈ st.activeSet, (st.site i).kind = .coupled →
    let κ := ((st.site i).a : ℂ) + ((st.site i).rExact)⁻¹
    Bf.c_κ s ≤ -κ.im ∧ -κ.im ≤ Bf.C_κ s ∧ ‖κ‖ ≤ Bf.C_κ s
  spatial_buf : ∀ i ∈ st.activeSet, ∀ j ∈ st.activeSet, i ≠ j →
    st.activeOffDiagWnorm i j ≤ Bf.C_sp s * (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar)
  broad_buf : ∀ z : {i // i ∈ st.activeSet} → ℂ, (∑ i, z i = 0) →
    Bf.c_broad s * (Traces.vecNormSq z + st.t0 * st.t * TrialUpdates.torusInvLap H.L (st.zeroPadActive z)) ≤
      st.activeInvForm z ∧
    st.activeInvForm z ≤
      Bf.C_broad s * (Traces.vecNormSq z + st.t0 * st.t * TrialUpdates.torusInvLap H.L (st.zeroPadActive z))

theorem BufferedLegal.toLegal {P : ScaleParams} {H : HorizonConfig P} {Bf : StageBuffers P H}
    {s : ℕ} {η : Torus3D H.L → Bool} {st : GlobalStageState H.L}
    (h : BufferedLegal P H Bf s η st) : LegalStageBoundary P H η st := h.legal

/-- Buffered legality of a family off a cut set. -/
def BufferedIn (P : ScaleParams) (H : HorizonConfig P) (Bf : StageBuffers P H) (s : ℕ)
    (η : Torus3D H.L → Bool) (st : ℝ → GlobalStageState H.L) (cuts : Finset ℝ) : Prop :=
  ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) → BufferedLegal P H Bf s η (st E)

theorem BufferedIn.toLegal {P : ScaleParams} {H : HorizonConfig P} {Bf : StageBuffers P H}
    {s : ℕ} {η : Torus3D H.L → Bool} {st : ℝ → GlobalStageState H.L} {cuts : Finset ℝ}
    (h : BufferedIn P H Bf s η st cuts) :
    ∀ E ∈ Set.Ioo P.u P.v, E ∉ (cuts : Set ℝ) → (st E).stage = s ∧ LegalStageBoundary P H η (st E) :=
  fun E hE hc => ⟨(h E hE hc).stage_eq, (h E hE hc).legal⟩

/-- **Auxiliary drift stays buffered.** If `|a| ≤ M_aux(s)` and the per-stage room
`M_aux(s+1) - M_aux(s)` covers `ℓ √(w t)`, then the concrete auxiliary slot update stays inside
`M_aux(s+1)`, for either fair sign. -/
theorem aux_drift_buffered {P : ScaleParams} {H : HorizonConfig P} (Bf : StageBuffers P H)
    {s : ℕ} {t : ℝ} (sd : SiteData) (hℓ : 0 ≤ sd.ℓ) (ha : |sd.a| ≤ Bf.M_aux s)
    (hroom : sd.ℓ * Real.sqrt (P.w * t) ≤ Bf.M_aux (s + 1) - Bf.M_aux s) (ξ : Bool) (G_xx : ℂ) :
    |(OrdinaryTile.auxSlotUpdate P t sd ξ G_xx).1.a| ≤ Bf.M_aux (s + 1) := by
  have hδ : 0 ≤ sd.ℓ * Real.sqrt (P.w * t) := mul_nonneg hℓ (Real.sqrt_nonneg _)
  have hsv : |Anderson3D.signVal ξ| = 1 := by cases ξ <;> simp [Anderson3D.signVal]
  simp only [OrdinaryTile.auxSlotUpdate]
  calc |sd.a + Anderson3D.signVal ξ * sd.ℓ * Real.sqrt (P.w * t)|
      ≤ |sd.a| + |Anderson3D.signVal ξ * sd.ℓ * Real.sqrt (P.w * t)| := abs_add_le _ _
    _ = |sd.a| + sd.ℓ * Real.sqrt (P.w * t) := by
        rw [mul_assoc, abs_mul, hsv, one_mul, abs_of_nonneg hδ]
    _ ≤ Bf.M_aux (s + 1) := by linarith

/-- **Reset move stays buffered (imaginary part of `r`).** If `Im r ≥ c_r(s)` before the reset
and the reset displacement satisfies `‖z‖ ≤ c_r(s) - c_r(s+1)`, then `Im (r + z) ≥ c_r(s+1)`. -/
theorem reset_im_buffered {P : ScaleParams} {H : HorizonConfig P} (Bf : StageBuffers P H)
    {s : ℕ} (r z : ℂ) (hr : Bf.c_r s ≤ r.im) (hz : ‖z‖ ≤ Bf.c_r s - Bf.c_r (s + 1)) :
    Bf.c_r (s + 1) ≤ (r + z).im := by
  have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have h2 : -|z.im| ≤ z.im := neg_abs_le z.im
  rw [Complex.add_im]; linarith

/-- With buffered input, the margin hypothesis `hr_margin` of
`prelimSweep_and_firstReset_legal` holds for `c_r_pre := c_r(s)`, `C_r_pre := C_r(s)` as soon as
the reset displacement bound `θ₁` fits in the per-stage room. This is exactly what the
unbuffered invariant cannot provide (`GapALegalAudit.reset_margin_forces_zero_displacement`). -/
theorem hr_margin_of_buffered {P : ScaleParams} {H : HorizonConfig P} (Bf : StageBuffers P H)
    {s : ℕ} {θ₁ : ℝ} (hθ : θ₁ ≤ Bf.c_r s - Bf.c_r (s + 1))
    (hθ' : θ₁ ≤ Bf.C_r (s + 1) - Bf.C_r s) :
    P.c_r ≤ Bf.c_r s - θ₁ ∧ Bf.C_r s + θ₁ ≤ P.C_r := by
  have h1 := Bf.hc_r (s + 1); have h2 := Bf.hC_r (s + 1)
  constructor <;> linarith

end

end Anderson3D.GapALegal
