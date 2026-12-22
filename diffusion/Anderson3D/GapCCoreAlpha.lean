import Anderson3D.GapCCoreFamily

/-!
# Part C, commit core: the commit family for a general budget exponent

The sweep and the commit use one buffer profile and one budget `budget3 H α Cθ`, and the form errors
at the end of the sweep need `α = aStarPar / 2`.  The commit loses only `Cθ * rootEps t`, so it works
for every `α ≤ rootExp = sPar / 2`, with the same constants `K`, `Cθ`, `t₀`.

* `rootEps_le_budget3` : the loss of the commit is within `budget3 H α Cθ`.
* `CoreNumA`, `commitFamilyA`, `exists_band_coreA` : `CoreNum`, `commitFamily`, `exists_band_core`
  for the exponent `α`.
-/

namespace Anderson3D.GapCCore

open Set
open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.SweepReset
open Anderson3D.HeatExec Anderson3D.Multiscale Anderson3D.Multiscale.MasterRepair3
open Anderson3D.GapBIn Anderson3D.GapCGlue Anderson3D.GapCLegal Anderson3D.GapALegal
open Anderson3D.GapCRow Anderson3D.GapAReset2 Anderson3D.FullAssemblyRepaired3
open Anderson3D.FullAssemblyRepaired (bandP)
open Anderson3D.Stage0Discharge AndersonTools

noncomputable section

/-- **The loss of the commit is within the budget with exponent `α`.** -/
theorem rootEps_le_budget3 {P : ScaleParams} (H : HorizonConfig P) {α Cθ : ℝ} (hα : α ≤ rootExp)
    (hCθ : 0 ≤ Cθ) (s : ℕ) : Cθ * rootEps (H.clock (s + 1)) ≤ budget3 H α Cθ s := by
  have ht := H.clock_pos (s + 1)
  have ht1 := H.clock_le_one (s + 1)
  have hlog : 0 ≤ Real.log (2 / H.clock (s + 1)) :=
    Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge ht ht1 hα) hlog) hCθ

section Family

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {I : Buf0.Incl P} {π : Buf0.Par}

/-- The numeric hypotheses of the commit family at one horizon, for the budget exponent `α`. -/
structure CoreNumA (P₀ : ScaleParams) (α Cθ t₀ : ℝ) (H : HorizonConfig P) (I : Buf0.Incl P)
    (π : Buf0.Par) (C_ord c_o : ℝ) : Prop where
  par : ParEq P₀ P
  clock : H.clock 0 ≤ t₀
  num : InstallNumerics P H (stdScales H C_ord c_o)
  h4 : H.clock 0 ≤ 1 / 4
  entry : ∀ s, HeatEntryClockOK P (H.clock s)
  small : ∀ s, RowSmall P (H.clock s)
  tail : ∀ s, RowTail P (H.clock s)
  rooms : ∀ s, Buf0.AllRooms P H I π s (budget3 H α Cθ s)

/-- **The commit family of the assembly** for the budget exponent `α ≤ rootExp`. -/
def commitFamilyA {P₀ : ScaleParams} {C C₁ K α Cθ t₀ C_ord c_o : ℝ} (hα : α ≤ rootExp) (hCθ : 0 ≤ Cθ)
    (hK : CoreConsts P₀ (cOut P C) C₁ K Cθ t₀) (N : CoreNumA P₀ α Cθ t₀ H I π C_ord c_o)
    (hC : 0 ≤ C) {Qmx : FamPred H PrivCoord PrivVal}
    (node : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ) (B0 : ℕ)
    (more : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
      StageTransitionOutput P H (fullOmegaTrueSign ω) s.val → Finset ℝ)
    (hrc : ∀ ω (s : Fin H.m), s.val + 1 ≤ H.J_clear →
      ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
      bufMidC I π C_ord c_o (ExtraQm π C₁ Qmx) (s.val + 1) ω pre.nextState pre.stageCuts →
      RecConst pre (node ω s))
    (S : ∀ ω (s : Fin H.m), s.val + 1 ≤ H.J_clear →
      ∀ pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val,
      bufMidC I π C_ord c_o (ExtraQm π C₁ Qmx) (s.val + 1) ω pre.nextState pre.stageCuts →
      StoredReset ω s.val pre
        (clrV pre (node ω s) B0 C (clrCuts pre (node ω s) B0 ∪ extraCuts node B0 C more ω s pre))
        (clrF pre (node ω s) B0 C (clrCuts pre (node ω s) B0 ∪ extraCuts node B0 C more ω s pre))
        (clrCuts pre (node ω s) B0 ∪ extraCuts node B0 C more ω s pre) (coreRad H K s.val)) :
    CommitFamily3 I π C_ord c_o (ExtraQm π C₁ Qmx) (budget3 H α Cθ) :=
  commitFamily3Of node B0 C (extraCuts node B0 C more) (fun s _ => N.entry (s.val + 1)) hrc
    fun ω s hJ pre hb => resetPart_of_buf hK N.par ((GapC.clock_le_zero H s.val).trans N.clock) N.num
      N.h4 (N.entry _) hJ (N.small _) (N.tail _) hC pre hb (hrc ω s hJ pre hb)
      Finset.subset_union_left (N.rooms s.val) (rootEps_le_budget3 H hα hCθ s.val) (S ω s hJ pre hb)

end Family

section Band

variable {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q)
  (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc)

/-- **Constants of the commit core for the band and the budget exponent `α`**, fixed before `σ`.
`K`, `t₀`, `P₀`, `σ₁` and the smallest `Cθ` do not depend on `α`; every larger `Cθ` works. -/
theorem exists_band_coreA {C C₁ : ℝ} (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) :
    ∃ K : ℝ, 0 < K ∧ ∃ Cθ₀ : ℝ, 0 < Cθ₀ ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ P₀ : ScaleParams, ∃ σ₁ : ℝ, 0 < σ₁ ∧
      ∀ (σ_exec σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b)) (Cθ : ℝ),
        Cθ₀ ≤ Cθ →
        CoreConsts P₀ (cOut (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) C) C₁ K Cθ t₀ ∧
        ∀ {B0 : ℕ} {α Kc C_g C_ord c_o : ℝ} (hα : 0 < α), 0 ≤ Kc → 0 ≤ C_g → 1 ≤ C_ord → 0 < c_o →
          c_o ≤ 1 → σ ≤ σ₁ → σ ≤ sigma3 ha hab hb q hq_lo hq_lt1 Nc hNc B0 α Cθ Kc C_g C_ord c_o →
          ∀ H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt),
            CoreNumA P₀ α Cθ t₀ H (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
              (profile3 q hq_lo hq_lt1 hα) C_ord c_o := by
  have hT := stage0SigmaThresh_pos ha hab hb
  set P₀ := mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc (stage0SigmaThresh a b / 2)
    (half_pos hT) (half_lt_self hT) with hP₀
  have hgap : stage0Csharp (bandDelta P₀.u P₀.v) < P₀.C_sharp := by
    have h := stage0Csharp_pos (bandDelta_pos P₀.hu_gt P₀.hv_lt)
    change _ < 2 * stage0Csharp (bandDelta P₀.u P₀.v)
    linarith
  have hCo : 0 ≤ cOut P₀ C := (by linarith : (0 : ℝ) ≤ 2 * (5 / 4 * C) + 8).trans (le_max_left _ _)
  obtain ⟨K, hK, Cθ₀, hCθ₀, t₀, ht₀, -, h⟩ := exists_coreConsts P₀ hCo hC₁ hgap
  obtain ⟨t₁, ht₁, -, h1⟩ := exists_commit_thresh P₀ (C_out := 0) (C₀ := 0) (C_D := 0) le_rfl
    (by norm_num : (0 : ℝ) < 3 / 4) (sub_one_lt P₀.ρ_shift)
  have hτ : 0 < min t₀ t₁ := lt_min ht₀ ht₁
  refine ⟨K, hK, Cθ₀, hCθ₀, t₀, ht₀, P₀, Real.sqrt (min t₀ t₁) / 2, half_pos (Real.sqrt_pos.mpr hτ),
    fun σ_exec σ hσ0 hσ_lt Cθ hCθ => ?_⟩
  have N : ParEq P₀ (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) :=
    parEq_band ha hab hb q hq_lo hq_lt1 Nc hNc _ _ hσ0 (hσ_lt.trans_le (min_le_right _ _))
  refine ⟨?_, fun {B0 α Kc C_g C_ord c_o} hα hKc hCg hCo' hco hco1 hσ1 hσ3 H => ?_⟩
  · intro P hP H I π s η st V F leaf ε₀ hcl R hfr hTT hbuf hroom hR hε
    refine h P hP H I π s η st V F leaf ε₀ hcl R hfr hTT hbuf hroom hR (le_trans ?_ hε)
    have ht : st.t = H.clock (s + 1) := by rw [hbuf.legal.t_eq, hbuf.stage_eq]
    refine mul_le_mul_of_nonneg_right hCθ (mul_nonneg (Real.rpow_nonneg ?_ _) (Real.log_nonneg ?_))
    · rw [ht]; exact (H.clock_pos _).le
    · rw [ht, le_div_iff₀ (H.clock_pos _)]; linarith [H.clock_le_one (s + 1)]
  obtain ⟨g1, g2, g3, -⟩ := small3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H
    hα (hCθ₀.trans_le hCθ) hKc hCg hCo' hco hco1 hσ3
  have hcl : H.clock 0 ≤ min t₀ t₁ := GapC.clock_zero_le_of_sigma H hτ.le hσ1
  have h2 := fun s => h1 _ N.toNumEq (H.clock s) (H.clock_pos s)
    ((GapC.clock_le_zero H s).trans (hcl.trans (min_le_right _ _)))
  exact ⟨N, hcl.trans (min_le_left _ _), g1, g2, fun s => (h2 s).1, fun s => (h2 s).2.1,
    fun s => (h2 s).2.2.1, g3⟩

end Band

end

end Anderson3D.GapCCore
