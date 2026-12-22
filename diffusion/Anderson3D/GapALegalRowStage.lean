import Anderson3D.GapAPreSweep
import Anderson3D.GapALegalBuffer
import Anderson3D.Buf0Budget

/-!
# Part A, O3: coordinates at the start of a stage from the buffered legal state

`stageSites_of_buffered`: `GapAPre.StageSites` from `BufferedLegal`, when the buffers of the stage lie
inside the absolute constants with margin `4 η`. The sign rule `decide (0 < a)` and the consistency
`a² + t_s = λ²` determine the report, so the planned reports are not needed.

* `coordMargin_of_profile`: the margin holds at every stage where the buffer profile is at most
  `θ < 1`, for `4 η ≤ (1 - θ) · gap`, uniformly in the stage.
* `coordMargin_Bf`, `coordMargin_BfMid`, `coordMargin_BfSplice`: the margin at EVERY stage for the
  three families of the run, under the one condition `4 η ≤ (1 - τ) / 2 · gapMin P`.
* `LamSlack`: this condition for `η = max (4 λ C_r²) (20 λ C_r C_A)`, the least `η` of `CoordSmall`.
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile
open Anderson3D.OrdinaryTile.GapAPre hiding SiteOK
open Anderson3D.Buf0 Anderson3D.Stage0Discharge
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- The buffers of stage `s` lie inside the absolute constants, with margin `4 η`. -/
structure CoordMargin (Bf : StageBuffers P H) (s : ℕ) (η : ℝ) : Prop where
  c_r : P.c_r + 4 * η ≤ Bf.c_r s
  C_r : Bf.C_r s ≤ P.C_r - 4 * η
  c_A : P.c_A + 4 * η ≤ Bf.c_A s
  C_A : Bf.C_A s ≤ P.C_A - 4 * η

/-- The square of the report is `λ² - t_s`. -/
lemma stage_reportMag_sq (H : HorizonConfig P) (s : ℕ) :
    Replay.reportMag P.σ P.q H.m s ^ 2 + H.clock s = Replay.lambdaSq P.σ P.q H.m := by
  have hq : P.q ^ s ≤ 1 := pow_le_one₀ P.hq0.le P.hq_lt1.le
  have hl := Replay.lambdaSq_nonneg (σ := P.σ) P.hq0 P.hq_lt1 H.hm_pos
  unfold Replay.reportMag HorizonConfig.clock Replay.clockM
  rw [Real.sq_sqrt (mul_nonneg hl (by linarith))]
  ring

/-- A consistent value is the report with its own sign. -/
lemma eq_reportVal_of_cons (H : HorizonConfig P) {s : ℕ} {a : ℝ}
    (h : a ^ 2 + H.clock s = Replay.lambdaSq P.σ P.q H.m) :
    a = Replay.reportVal P.σ P.q H.m s (Anderson3D.signVal (decide (0 < a))) := by
  have h1 := stage_reportMag_sq H s
  have h2 := Replay.reportMag_nonneg P.σ P.q H.m s
  have h3 : |a| = Replay.reportMag P.σ P.q H.m s := by
    rw [← abs_of_nonneg h2]; exact (sq_eq_sq_iff_abs_eq_abs _ _).1 (by linarith)
  unfold Replay.reportVal
  rw [← h3]
  by_cases ha : 0 < a
  · rw [decide_eq_true ha, abs_of_pos ha]; simp [Anderson3D.signVal]
  · rw [decide_eq_false ha, abs_of_nonpos (not_lt.1 ha)]; simp [Anderson3D.signVal]

/-- **`StageSites` from the buffered legal state.** -/
theorem stageSites_of_buffered {Bf : StageBuffers P H} {s : ℕ} {ηs : Torus3D H.L → Bool}
    {st0 : GlobalStageState H.L} {η : ℝ} (hb : BufferedLegal P H Bf s ηs st0)
    (hm : CoordMargin Bf s η) (hck : ∀ v ∈ st0.activeSet, (st0.site v).clockIdx = s)
    (haux : ∀ v, (st0.site v).kind = .auxiliary → (st0.site v).pending = true) :
    StageSites P H s (P.C_r + 1) η st0 := by
  have hmem : ∀ v, (st0.site v).kind ≠ .terminal → v ∈ st0.activeSet := fun v hv => by
    simpa [GlobalStageState.activeSet] using hv
  have ht : st0.t = H.clock s := by rw [hb.legal.t_eq, hb.stage_eq]
  refine ⟨fun v hv => ?_, fun v hv => hck v (hmem v hv), fun v hk => ?_, haux⟩
  · have hv' := hmem v hv
    have hA : siteAv (H.clock s) (st0.site v) 1 = st0.siteA v := by
      unfold siteAv GlobalStageState.siteA; rw [one_mul, ht]
    have hr := hb.r_buf v hv'
    have hAb := hb.A_buf v hv'
    exact
      { r_lo := hm.c_r.trans hr.1
        r_hi := hr.2.2.trans hm.C_r
        A_lo := by rw [hA]; exact hm.c_A.trans hAb.1
        A_hi := by rw [hA]; exact hAb.2.1.trans hm.C_A
        ell_nn := fun _ => P.hcell_pos.le.trans (hb.legal.ell_bounds v hv').1
        mass_lo := P.hq_lt1.le
        mass_hi := le_rfl
        cons := fun hk => by rw [one_mul, ← ht]; exact hb.legal.coupled_cons v hv' hk
        rep := fun hk => by
          unfold siteRep
          rw [hck v hv']
          exact eq_reportVal_of_cons H (by rw [← ht]; exact hb.legal.coupled_cons v hv' hk)
        clock := Or.inl (hck v hv')
        aux := fun hk hp => by rw [haux v hk] at hp; cases hp }
  · have hv' := hmem v (by rw [hk]; decide)
    have h1 := hb.legal.stored_prec v hv'
    have h2 := (hb.legal.r_bounds v hv').2.2
    have h3 : st0.t ^ (5000 : ℕ) ≤ 1 := by
      rw [ht]; exact pow_le_one₀ (H.clock_pos s).le (H.clock_le_one s)
    have h4 := norm_sub_norm_le (st0.site v).rStored (st0.site v).rExact
    linarith

/-- **Uniform margin from a profile bounded by `θ < 1`.** -/
theorem coordMargin_of_profile (I : Incl P) (p : Profile) {s : ℕ} {θ η : ℝ} (hp : p.f s ≤ θ)
    (h1 : 4 * η ≤ (1 - θ) * (stage0mR (bandDelta P.u P.v) - P.c_r))
    (h2 : 4 * η ≤ (1 - θ) * (P.C_r - 2 * stage0MR)) (h3 : 4 * η ≤ (1 - θ) * (999 / 1000 - P.c_A))
    (h4 : 4 * η ≤ (1 - θ) * (P.C_A - 1001 / 1000)) :
    CoordMargin (bufOf P H I p) s η := by
  have k1 := mul_le_mul_of_nonneg_right hp (sub_nonneg.2 I.hcr)
  have k2 := mul_le_mul_of_nonneg_right hp (sub_nonneg.2 I.hCr)
  have k3 := mul_le_mul_of_nonneg_right hp (sub_nonneg.2 I.hcA)
  have k4 := mul_le_mul_of_nonneg_right hp (sub_nonneg.2 I.hCA)
  constructor
  · change _ ≤ lin _ _ _; unfold lin; linarith
  · change lin _ _ _ ≤ _; unfold lin; linarith
  · change _ ≤ lin _ _ _; unfold lin; linarith
  · change lin _ _ _ ≤ _; unfold lin; linarith

/-- **The margin at every stage**, for every family read off the half-step profile. -/
theorem coordMargin_profile (I : Incl P) (π : Par) (idx : ℕ → ℕ) (hidx : ∀ k, idx k ≤ idx (k + 1))
    (s : ℕ) {η : ℝ} (hη : 4 * η ≤ (1 - π.τ) / 2 * gapMin P) :
    CoordMargin (bufOf P H I (π.profile idx hidx)) s η := by
  have hτ : 0 ≤ (1 - π.τ) / 2 := (half_pos (sub_pos.2 π.hτ1)).le
  have key : ∀ g : ℝ, gapMin P ≤ g → 4 * η ≤ (1 - (1 + π.τ) / 2) * g := fun g hg => by
    have h := mul_le_mul_of_nonneg_left hg hτ
    linarith
  have hg := le_refl (gapMin P)
  conv at hg => rhs; unfold gapMin
  simp only [le_min_iff] at hg
  obtain ⟨g1, g2, g3, g4, -⟩ := hg
  exact coordMargin_of_profile I _ (π.frac_le_theta _) (key _ g1) (key _ g2) (key _ g3) (key _ g4)

theorem coordMargin_Bf (I : Incl P) (π : Par) (s : ℕ) {η : ℝ}
    (hη : 4 * η ≤ (1 - π.τ) / 2 * gapMin P) : CoordMargin (Bf P H I π) s η :=
  coordMargin_profile I π _ _ s hη

theorem coordMargin_BfMid (I : Incl P) (π : Par) (s : ℕ) {η : ℝ}
    (hη : 4 * η ≤ (1 - π.τ) / 2 * gapMin P) : CoordMargin (BfMid P H I π) s η :=
  coordMargin_profile I π _ _ s hη

theorem coordMargin_BfSplice (I : Incl P) (π : Par) (k s : ℕ) {η : ℝ}
    (hη : 4 * η ≤ (1 - π.τ) / 2 * gapMin P) : CoordMargin (BfSplice P H I π k) s η :=
  coordMargin_profile I π _ _ s hη

/-- The least margin allowed by `CoordSmall`. -/
def lamEta (P : ScaleParams) (lam : ℝ) : ℝ := max (4 * lam * P.C_r ^ 2) (20 * lam * P.C_r * P.C_A)

/-- **The condition on `λ` for the slack**: `λ` is small against the fixed slack of the buffers. It
involves neither the stage nor the horizon. -/
def LamSlack (P : ScaleParams) (π : Par) (lam : ℝ) : Prop :=
  4 * lam * P.C_r ≤ 1 ∧ 4 * lamEta P lam ≤ (1 - π.τ) / 2 * gapMin P

/-- `LamSlack` passes to smaller `λ`. -/
lemma LamSlack.anti {π : Par} {lam lam' : ℝ} (h : LamSlack P π lam) (hl : lam' ≤ lam) :
    LamSlack P π lam' := by
  have h1 := C_r_pos P
  have h2 := C_A_pos P
  have e1 : 4 * lam' * P.C_r ^ 2 ≤ 4 * lam * P.C_r ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e2 : 20 * lam' * P.C_r * P.C_A ≤ 20 * lam * P.C_r * P.C_A :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h1.le) h2.le
  have e3 : lamEta P lam' ≤ lamEta P lam := max_le_max e1 e2
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith) h1.le).trans h.1, by linarith [h.2]⟩

/-- **`CoordSmall` and the margin at every stage** from `LamSlack`, for the entering buffers of a
sweep. -/
theorem coordSmall_of_lamSlack (I : Incl P) (π : Par) (h : LamSlack P π H.lam) :
    CoordSmall P H (lamEta P H.lam) ∧ ∀ s, CoordMargin (Bf P H I π) s (lamEta P H.lam) := by
  have h0 := lam_nonneg H
  have h1 := C_r_pos P
  exact ⟨⟨(by positivity : (0 : ℝ) ≤ 4 * H.lam * P.C_r ^ 2).trans (le_max_left _ _), h.1,
    le_max_left _ _, le_max_right _ _⟩, fun s => coordMargin_Bf I π s h.2⟩

end

end Anderson3D.GapALegal
