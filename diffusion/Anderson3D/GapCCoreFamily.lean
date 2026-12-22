import Anderson3D.GapCCorePart

/-!
# Part C, commit core, part 5: the commit family

* `parEq_band` : the band parameters at two values of `σ` agree in every numeric constant.
* `commitFamily` : `CommitFamily3` with the cuts `clrCuts ∪ (poleCuts ∪ more)`; `more` is free, for the
  cuts of the stored run. Inputs: `RecConst` for the node cuts, and `StoredReset`.
* `exists_band_core` : the constants `K`, `Cθ` and the threshold in `σ`, fixed before `σ`, with which
  all numeric hypotheses of `commitFamily` hold for every horizon.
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

section Family

variable {P : ScaleParams} {H : HorizonConfig P}
  {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {I : Buf0.Incl P} {π : Buf0.Par}

/-- The numeric hypotheses of the commit family at one horizon. -/
structure CoreNum (P₀ : ScaleParams) (C C₁ K Cθ t₀ : ℝ) (H : HorizonConfig P) (I : Buf0.Incl P)
    (π : Buf0.Par) (C_ord c_o : ℝ) : Prop where
  par : ParEq P₀ P
  clock : H.clock 0 ≤ t₀
  num : InstallNumerics P H (stdScales H C_ord c_o)
  h4 : H.clock 0 ≤ 1 / 4
  entry : ∀ s, HeatEntryClockOK P (H.clock s)
  small : ∀ s, RowSmall P (H.clock s)
  tail : ∀ s, RowTail P (H.clock s)
  rooms : ∀ s, Buf0.AllRooms P H I π s (budget3 H (Freedman.sPar / 2) Cθ s)

/-- All cuts added to `clrCuts`: the terminal poles and the free part. -/
abbrev extraCuts (node : FullOmega H.L H.m PrivCoord PrivVal → Fin H.m → Torus3D H.L → Finset ℝ)
    (B0 : ℕ) (C : ℝ) (more : ∀ (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m),
      StageTransitionOutput P H (fullOmegaTrueSign ω) s.val → Finset ℝ)
    (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
    (pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val) : Finset ℝ :=
  poleCuts pre (node ω s) B0 C ∪ more ω s pre

/-- **The commit family of the assembly.** The stored values of the second reset are the input `S`. -/
def commitFamily {P₀ : ScaleParams} {C C₁ K Cθ t₀ C_ord c_o : ℝ}
    (hK : CoreConsts P₀ (cOut P C) C₁ K Cθ t₀) (N : CoreNum P₀ C C₁ K Cθ t₀ H I π C_ord c_o)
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
    CommitFamily3 I π C_ord c_o (ExtraQm π C₁ Qmx) (budget3 H (Freedman.sPar / 2) Cθ) :=
  commitFamily3Of node B0 C (extraCuts node B0 C more) (fun s _ => N.entry (s.val + 1)) hrc
    fun ω s hJ pre hb => resetPart_of_buf hK N.par ((GapC.clock_le_zero H s.val).trans N.clock) N.num
      N.h4 (N.entry _) hJ (N.small _) (N.tail _) hC pre hb (hrc ω s hJ pre hb)
      Finset.subset_union_left (N.rooms s.val) le_rfl (S ω s hJ pre hb)

end Family

/-! ## The band parameters -/

section Band

variable {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q)
  (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc)

theorem parEq_band {σ σ' : ℝ} (hσ0 : 0 < σ) (hσ : σ < stage0SigmaThresh a b) (hσ0' : 0 < σ')
    (hσ' : σ' < stage0SigmaThresh a b) :
    ParEq (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ hσ0 hσ)
      (mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc σ' hσ0' hσ') where
  toNumEq := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  u := rfl
  v := rfl
  q := rfl
  c_κ := rfl
  C_κ := rfl
  c_ell := rfl
  c_broad := rfl
  C_broad := rfl
  C_sharp := rfl

/-- **Constants of the commit core for the band**, fixed before `σ`: with them every numeric
hypothesis of `commitFamily` holds for all `σ ≤ σ₁`, `σ ≤ sigma3 …`, and every horizon. -/
theorem exists_band_core {C C₁ : ℝ} (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) :
    ∃ K : ℝ, 0 < K ∧ ∃ Cθ : ℝ, 0 < Cθ ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ P₀ : ScaleParams, ∃ σ₁ : ℝ, 0 < σ₁ ∧
      ∀ (σ_exec σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b)),
        CoreConsts P₀ (cOut (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) C) C₁ K Cθ t₀ ∧
        ∀ {B0 : ℕ} {Kc C_g C_ord c_o : ℝ}, 0 ≤ Kc → 0 ≤ C_g → 1 ≤ C_ord → 0 < c_o → c_o ≤ 1 →
          σ ≤ σ₁ → σ ≤ sigma3 ha hab hb q hq_lo hq_lt1 Nc hNc B0 (Freedman.sPar / 2) Cθ Kc C_g C_ord
            c_o →
          ∀ H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt),
            CoreNum P₀ C C₁ K Cθ t₀ H (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
              (profile3 q hq_lo hq_lt1 (half_pos Freedman.sPar_pos)) C_ord c_o := by
  have hT := stage0SigmaThresh_pos ha hab hb
  set P₀ := mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 Nc hNc (stage0SigmaThresh a b / 2)
    (half_pos hT) (half_lt_self hT) with hP₀
  have hgap : stage0Csharp (bandDelta P₀.u P₀.v) < P₀.C_sharp := by
    have h := stage0Csharp_pos (bandDelta_pos P₀.hu_gt P₀.hv_lt)
    change _ < 2 * stage0Csharp (bandDelta P₀.u P₀.v)
    linarith
  have hCo : 0 ≤ cOut P₀ C := (by linarith : (0 : ℝ) ≤ 2 * (5 / 4 * C) + 8).trans (le_max_left _ _)
  obtain ⟨K, hK, Cθ, hCθ, t₀, ht₀, -, h⟩ := exists_coreConsts P₀ hCo hC₁ hgap
  obtain ⟨t₁, ht₁, -, h1⟩ := exists_commit_thresh P₀ (C_out := 0) (C₀ := 0) (C_D := 0) le_rfl
    (by norm_num : (0 : ℝ) < 3 / 4) (sub_one_lt P₀.ρ_shift)
  have hτ : 0 < min t₀ t₁ := lt_min ht₀ ht₁
  refine ⟨K, hK, Cθ, hCθ, t₀, ht₀, P₀, Real.sqrt (min t₀ t₁) / 2, half_pos (Real.sqrt_pos.mpr hτ),
    fun σ_exec σ hσ0 hσ_lt => ?_⟩
  have N : ParEq P₀ (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) :=
    parEq_band ha hab hb q hq_lo hq_lt1 Nc hNc _ _ hσ0 (hσ_lt.trans_le (min_le_right _ _))
  refine ⟨h, fun {B0 Kc C_g C_ord c_o} hKc hCg hCo' hco hco1 hσ1 hσ3 H => ?_⟩
  obtain ⟨g1, g2, g3, -⟩ := small3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H
    (half_pos Freedman.sPar_pos) hCθ hKc hCg hCo' hco hco1 hσ3
  have hcl : H.clock 0 ≤ min t₀ t₁ := GapC.clock_zero_le_of_sigma H hτ.le hσ1
  have h2 := fun s => h1 _ N.toNumEq (H.clock s) (H.clock_pos s)
    ((GapC.clock_le_zero H s).trans (hcl.trans (min_le_right _ _)))
  exact ⟨N, hcl.trans (min_le_left _ _), g1, g2, fun s => (h2 s).1, fun s => (h2 s).2.1,
    fun s => (h2 s).2.2.1, g3⟩

end Band

end

end Anderson3D.GapCCore
