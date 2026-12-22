import Anderson3D.GapCCoreRun
import Anderson3D.MasterRepair3Constants

/-!
# Part C, commit core: the numeric hypotheses from the constants of the assembly

* `coreNumA_of_facts` : `CoreNumA` for the band from `Facts3` and `CommitClock`, when the further clock
  condition `Ex` contains `t ≤ t₀`.
* `exists_core_band` : the constants `K`, `Cθ₀`, `t₀` of the commit core at the reference parameters
  `bandRef`, for the band parameters at every `σ` and every `Cθ ≥ Cθ₀`; `Cθ₀` goes into the slot `Cx` of
  `exists_constants3`.
* `coreEx` : the clock condition of the commit core; it holds for all small `t`.
-/

namespace Anderson3D.GapCCore

open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.HeatExec Anderson3D.Multiscale
open Anderson3D.GapBIn Anderson3D.GapCGlue Anderson3D.GapCLegal Anderson3D.GapALegal
open Anderson3D.GapCRow Anderson3D.GapAReset2 Anderson3D.FullAssemblyRepaired3
open Anderson3D.FullAssemblyRepaired (bandP)
open Anderson3D.Stage0Discharge AndersonTools

noncomputable section

/-- **Clock condition of the commit core**: below the threshold `t₀` of the core constants, and the
start of the stored second reset within `κ / log (2/t)`. -/
def coreEx (Cθ t₀ κ t : ℝ) : Prop :=
  t ≤ t₀ ∧ Cθ * (t ^ exp3 * Real.log (2 / t)) + t ^ (5000 : ℕ) ≤ κ / Real.log (2 / t)

theorem coreEx_eventually {Cθ t₀ κ : ℝ} (hCθ : 0 ≤ Cθ) (ht₀ : 0 < t₀) (hκ : 0 < κ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), coreEx Cθ t₀ κ t := by
  obtain ⟨t₁, h1, -, h⟩ := exists_start_clockA exp3_pos exp3_le hCθ hκ
  filter_upwards [Ioo_mem_nhdsGT (lt_min ht₀ h1)] with t ht
  exact ⟨ht.2.le.trans (min_le_left _ _), h t ht.1 (ht.2.le.trans (min_le_right _ _))⟩

section Band

variable {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q)
  (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc)

/-- **Constants of the commit core at the reference parameters**, before `σ`. -/
theorem exists_core_band {C C₁ : ℝ} (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) :
    ∃ K : ℝ, 0 < K ∧ ∃ Cθ₀ : ℝ, 0 < Cθ₀ ∧ ∃ t₀ : ℝ, 0 < t₀ ∧
      ∀ (σ_exec σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b)) (Cθ : ℝ),
        Cθ₀ ≤ Cθ → CoreConsts (bandRef ha hab hb q hq_lo hq_lt1 Nc hNc)
          (cOut (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) C) C₁ K Cθ t₀ := by
  set P₀ := bandRef ha hab hb q hq_lo hq_lt1 Nc hNc with hP₀
  have hgap : stage0Csharp (bandDelta P₀.u P₀.v) < P₀.C_sharp := by
    have h := stage0Csharp_pos (bandDelta_pos P₀.hu_gt P₀.hv_lt)
    change _ < 2 * stage0Csharp (bandDelta P₀.u P₀.v)
    linarith
  have hCo : 0 ≤ cOut P₀ C := (by linarith : (0 : ℝ) ≤ 2 * (5 / 4 * C) + 8).trans (le_max_left _ _)
  obtain ⟨K, hK, Cθ₀, hCθ₀, t₀, ht₀, -, h⟩ := exists_coreConsts P₀ hCo hC₁ hgap
  exact ⟨K, hK, Cθ₀, hCθ₀, t₀, ht₀, fun σ_exec σ hσ0 hσ_lt Cθ hCθ =>
    CoreConsts.mono (C_out := cOut P₀ C) h hCθ le_rfl⟩

/-- **`CoreNumA` for the band** from the facts of the assembly. -/
theorem coreNumA_of_facts {σ_exec σ : ℝ} {hσ0 : 0 < σ} {hσ_lt : σ < min σ_exec (stage0SigmaThresh a b)}
    {H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)} {B0 : ℕ}
    {Cθ C₁ ℓ t₀ κ C_out C₀ C_D : ℝ} {Ex : ℝ → Prop} (hEx : ∀ t, Ex t → coreEx Cθ t₀ κ t)
    (F : Facts3 H (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
      (profile3 q hq_lo hq_lt1 exp3_pos) B0 Cθ C₁ ℓ Ex)
    (R : ∀ s, CommitClock (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) C_out C₀ C_D
      (H.clock s)) :
    CoreNumA (bandRef ha hab hb q hq_lo hq_lt1 Nc hNc) exp3 Cθ t₀ H
      (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt) (profile3 q hq_lo hq_lt1 exp3_pos)
      (GapC.Geo.swCord Freedman.BPar 4096) (GapC.Geo.swSep q) where
  par := parEq_band ha hab hb q hq_lo hq_lt1 Nc hNc _ _ hσ0 (hσ_lt.trans_le (min_le_right _ _))
  clock := (hEx _ (F.extra 0)).1
  num := F.install
  h4 := F.quarter
  entry := fun s => (R s).1
  small := fun s => (R s).2.1
  tail := fun s => (R s).2.2.1
  rooms := F.rooms

end Band

end

end Anderson3D.GapCCore
