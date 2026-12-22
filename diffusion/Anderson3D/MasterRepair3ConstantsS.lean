import Anderson3D.MasterRepair3Constants
import Anderson3D.GapLocFirstStage

/-!
# The constants of the assembly, with the weaker input on the first stored reset

The theorems of `MasterRepair3Constants` with `GapLoc.StageInS` in place of `StageIn`: the precision of
the first stored reset is asked only where the exact root is known to be legal. The order of the constants,
the arguments and the conclusions are the same.

* `BandStageMapS`, `exists_after_qS`, `exists_constants3S`, `exists_constants3_runS`.
* `BandStageMapS.toBand` : the new stage map implies the old one.
-/

namespace Anderson3D.FullAssemblyRepaired3

open scoped Topology
open Filter
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge
open Anderson3D.Multiscale AndersonTools
open Anderson3D.FullAssemblyRepaired (bandP)
open Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.GapA.Exec Anderson3D.GapA.Sched

noncomputable section

/-! ## 1. After `q` -/

section AfterQ

variable {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q)
  (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc)

/-- **The stage map of the execution over the band**, with all smallness discharged: what is left is
the schedule, the reset radius and the per-stage inputs
`GapLoc.StageInS`, whose clause on the stored first reset may use the legality of the exact root. -/
def BandStageMapS (σ_exec σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt))
    (Λ₀ C_ρ₀ C₁ C₀ K C_D Cθ : ℝ) : Prop :=
  ∀ (PrivCoord : Type) (PrivVal : PrivCoord → Type)
    (Qx Qmx : Multiscale.MasterRepair3.FamPred H PrivCoord PrivVal) (D : ExecDataM _ H PrivCoord PrivVal),
    (∀ ω s, SchedOK D ω s) → (∀ s : Fin H.m, D.resetRad s = stdRad H K s) →
    (∀ ω (s : Fin H.m) st_in prevCuts,
      bufC (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
        (profile3 q hq_lo hq_lt1 exp3_pos) (GapC.Geo.swCord Freedman.BPar 4096) (GapC.Geo.swSep q)
        (ExtraQ (profile3 q hq_lo hq_lt1 exp3_pos) Qx) s ω st_in prevCuts →
      GapLoc.StageInS D ω s st_in prevCuts (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
        (profile3 q hq_lo hq_lt1 exp3_pos)
        (GapCLegal.stdScales H (GapC.Geo.swCord Freedman.BPar 4096) (GapC.Geo.swSep q))
        (GapAJoin.coreMG Λ₀ (1 / 2) CrB) Λ₀ C_ρ₀ (kappaSw q)
        (rhoSw (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)) C₁ C₀ C_D
        (budget3 H exp3 Cθ s) ∧
      Qmx (s + 1) ω (execNextM D ω s st_in) (execCutsM D ω s st_in prevCuts)) →
    StageMap (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
      (profile3 q hq_lo hq_lt1 exp3_pos) (GapC.Geo.swCord Freedman.BPar 4096) (GapC.Geo.swSep q)
      (C₁ + 1) Qx Qmx D

variable {ha hab hb q hq_lo hq_lt1 Nc hNc} in
/-- The new stage map implies the old one, since `StageIn` implies `StageInS`. -/
theorem BandStageMapS.toBand {σ_exec σ : ℝ} {hσ0 : 0 < σ} {hσ_lt : σ < min σ_exec (stage0SigmaThresh a b)}
    {H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)}
    {Λ₀ C_ρ₀ C₁ C₀ K C_D Cθ : ℝ}
    (h : BandStageMapS ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H Λ₀ C_ρ₀ C₁ C₀ K C_D Cθ) :
    BandStageMap ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H Λ₀ C_ρ₀ C₁ C₀ K C_D Cθ :=
  fun X V Qx Qmx D hO hr hin => h X V Qx Qmx D hO hr fun ω s st cuts hb' =>
    ⟨GapLoc.StageIn.toS (hin ω s st cuts hb').1, (hin ω s st cuts hb').2⟩

/-- **The constants after `q`.** For given constants `Λ₀, C_ρ₀, C₁` of the sweep end, the reset theorem
returns `C₀, K, C_b, C_D`; then `Cθ` is chosen above `C_b` and above any further constant `Cx`; last
one `σ_exec`, for any further clock condition `Ex` and any `λ` bound `ℓ`. -/
theorem exists_after_qS (B0 : ℕ) {Λ₀ C_ρ₀ C₁ : ℝ} (hΛ₀ : 0 ≤ Λ₀) (hCρ₀ : 0 ≤ C_ρ₀) (hC₁ : 0 ≤ C₁) :
    ∃ C₀ K C_b C_D : ℝ, 1 ≤ C₀ ∧ 0 < K ∧ 1 ≤ C_b ∧ 0 ≤ C_D ∧ ∀ Cx : ℝ, ∃ Cθ : ℝ, 0 < Cθ ∧ C_b ≤ Cθ ∧
      Cx ≤ Cθ ∧ 8 ≤ Cθ * Real.sqrt q ∧ ∀ (ℓ : ℝ) (Ex : ℝ → Prop), 0 < ℓ → (∀ᶠ t in 𝓝[>] (0 : ℝ), Ex t) →
      ∃ σ_exec : ℝ, 0 < σ_exec ∧
        σ_exec ≤ GapB.heatSigmaExec ha hab hb q hq_lo hq_lt1 Nc hNc B0 ∧
        σ_exec ≤ GapC.geoSigma q (60 * (Freedman.BPar : ℝ)) (GapC.Geo.swCord Freedman.BPar 4096)
          (GapC.Geo.swSep q) ∧
        ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
          (H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)),
          Facts3 H (incl3 ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt)
            (profile3 q hq_lo hq_lt1 exp3_pos) B0 Cθ (C₁ + 1) ℓ Ex ∧
          BandStageMapS ha hab hb q hq_lo hq_lt1 Nc hNc σ_exec σ hσ0 hσ_lt H Λ₀ C_ρ₀ C₁ C₀ K C_D Cθ := by
  have hq0 : 0 < q := by linarith
  set P₀ := bandRef ha hab hb q hq_lo hq_lt1 Nc hNc
  have hgain : 0 < GapALegalForm.capGain P₀.w P₀.ρ_shift :=
    GapALegalForm.capGain_pos P₀.hw_pos (by linarith [P₀.hw_lt_quarter]) (by linarith [P₀.hρ_lo]) P₀.hρ_lt1
  have hκ0 : 0 ≤ kappaSw q := by
    have := Real.rpow_nonneg hq0.le (1 - Freedman.deltaPar); unfold kappaSw; positivity
  obtain ⟨C₀, K, C_b, C_D, h1, h2, h3, h4, hmap⟩ := GapLoc.stageMap_of_inputs_start P₀.c_r P₀.c_A
    (GapAJoin.coreMG Λ₀ (1 / 2) CrB) P₀.C_A P₀.M_aux P₀.C_r P₀.ρ_shift P₀.C_met P₀.c_ell Λ₀ C_ρ₀
    (kappaSw q) (kappaMid q) (rhoSw P₀) (rhoMid P₀) C₁ (C₁ + 1) P₀.hcr_pos P₀.hcA_pos
    (GapAJoin.coreMG_nonneg hΛ₀ (by norm_num) CrB_nn) (P₀.hcA_pos.le.trans P₀.hcA_le) P₀.hMaux_pos.le
    (P₀.hcr_pos.le.trans P₀.hcr_le) (by linarith [P₀.hρ_lo]) P₀.hρ_lt1 P₀.hcell_pos hΛ₀ hCρ₀ hκ0
    (kappaSw_lt_kappaMid hq0 hq_lt1) (by unfold rhoSw; linarith) hC₁ (by linarith)
  refine ⟨C₀, K, C_b, C_D, h1, h2, h3, h4, fun Cx => ?_⟩
  have h8 : 8 ≤ max (max C_b Cx) 10 * Real.sqrt q := by
    have hs : (4 / 5 : ℝ) ≤ Real.sqrt q := Real.le_sqrt_of_sq_le (by linarith)
    have := le_max_right (max C_b Cx) 10
    nlinarith
  have hCθ : 0 < max (max C_b Cx) 10 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hb' : C_b ≤ max (max C_b Cx) 10 := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨max (max C_b Cx) 10, hCθ, hb', (le_max_right _ _).trans (le_max_left _ _), h8, ?_⟩
  intro ℓ Ex hℓ hEx
  obtain ⟨τ, hτ, hE⟩ := exists_clock_of_eventually hEx
  refine ⟨sigmaAll ha hab hb q hq_lo hq_lt1 Nc hNc B0 (max (max C_b Cx) 10) (C₁ + 1) τ ℓ,
    sigmaAll_pos ha hab hb q hq_lo hq_lt1 Nc hNc B0 hCθ (by linarith) hτ hℓ, sigmaAll_le_heat ..,
    sigmaAll_le_geo .., fun σ hσ0 hσ_lt H => ?_⟩
  have F := facts3_of_sigma ha hab hb q hq_lo hq_lt1 Nc hNc (B0 := B0) (ℓ := ℓ) hCθ
    (by linarith : 0 < C₁ + 1) hτ hE le_rfl hσ0 hσ_lt H
  refine ⟨F, fun PrivCoord PrivVal Qx Qmx D hO hrad hin => ?_⟩
  exact hmap _ H le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl _ _ _ _ exp3
    _ PrivCoord PrivVal Qx Qmx D F.small F.rooms exp3_le
    exp3_le_half hb' (show (0 : ℝ) ≤ 4 by norm_num)
    (show 2 * (4 : ℝ) ≤ max (max C_b Cx) 10 * Real.sqrt q by linarith) hO hrad hin

end AfterQ

/-! ## 2. The whole chain -/

/-- **All constants of the assembly in one order.**

1. `B = BPar`, `Nc = 4096`, `C_tile = schedC B`, `A_pass = aPass3 Cin`, `C_pre = cPre3 a b CH Cin`: before
   `q`, from the band and the entering row caps `CH`, `Cin`.
2. `q₀`; for `q ≥ q₀` the Gronwall condition holds for every `σ`, hence the tile thresholds exist.
3. `B0`, `Λ₀, C_ρ₀, C₁` of the sweep end and `C_out` of the heat outcome; then `C₀, K, C_b, C_D` of the
   first reset; then `Cx, C₀', C_D'` (constants of the second reset), which may depend on all of these;
   then `Cθ ≥ Cx`.
4. `σ_exec`, last, for any further clock condition `Ex` and `λ` bound `ℓ`.

Below `σ_exec`, for every horizon: `Facts3`, the clock conditions and margins of the commit rows, the
constants of the row induction, and the stage map. -/
theorem exists_constants3S {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {CH Cin : ℝ}
    (hCH : 0 ≤ CH) (hCin : 0 ≤ Cin) :
    ∃ q₀ : ℝ, 3 / 4 < q₀ ∧ q₀ < 1 ∧ ∀ (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1), q₀ ≤ q →
      (∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b),
        let P := mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ hσ0 hσ_lt
        OrdinaryTile.scalarCwS (cPre3 a b CH Cin) P.c_r P.C_r P.c_A P.C_A *
          (22 + Real.log (schedC Freedman.BPar)) * P.w < P.d_col / 4) ∧
      OrdinaryTile.GapACond.UniformTileThresholdsM ha hab hb q hq_lo hq_lt1 4096 (by norm_num)
        (cPre3 a b CH Cin) (schedC Freedman.BPar) Freedman.BPar (aPass3 Cin) ∧
      ∀ (B0 : ℕ) (Λ₀ C_ρ₀ C₁ C_out : ℝ), 0 ≤ Λ₀ → 0 ≤ C_ρ₀ → 0 ≤ C₁ →
      ∃ C₀ K C_b C_D : ℝ, 1 ≤ C₀ ∧ 0 < K ∧ 1 ≤ C_b ∧ 0 ≤ C_D ∧
      ∀ Cx C₀' C_D' : ℝ, ∃ Cθ : ℝ, 0 < Cθ ∧ C_b ≤ Cθ ∧ Cx ≤ Cθ ∧ 8 ≤ Cθ * Real.sqrt q ∧
      ∀ (ℓ : ℝ) (Ex : ℝ → Prop), 0 < ℓ → (∀ᶠ t in 𝓝[>] (0 : ℝ), Ex t) →
      ∃ σ_exec : ℝ, 0 < σ_exec ∧
        σ_exec ≤ GapB.heatSigmaExec ha hab hb q hq_lo hq_lt1 4096 (by norm_num) B0 ∧
        σ_exec ≤ GapC.geoSigma q (60 * (Freedman.BPar : ℝ)) (GapC.Geo.swCord Freedman.BPar 4096)
          (GapC.Geo.swSep q) ∧
        ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
          (H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ_exec σ hσ0 hσ_lt)),
          Facts3 H (incl3 ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ_exec σ hσ0 hσ_lt)
            (profile3 q hq_lo hq_lt1 exp3_pos) B0 Cθ (C₁ + 1) ℓ Ex ∧
          (∀ s, CommitClock (bandP ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ_exec σ hσ0 hσ_lt)
            C_out C₀' C_D' (H.clock s)) ∧
          (∀ s, ∃ h : H.clock s ∈ Clk,
            let R := rowR (parB ha hab hb (Ap := aPass3 Cin)
              (by linarith [aPass3_ge_one hCin])) hCH hCin ⟨H.clock s, h⟩
            R.g ≤ aPass3 Cin ∧ R.W₀ / R.m ≤ aPass3 Cin ∧ R.Λ ≤ 1 ∧ R.W₀ ≤ 2 * (Cin + 2) ∧
              R.H₀ ≤ 2 * (CH + 1) * H.clock s ^ (1 + Freedman.deltaPar) ∧ 15 * 4096 * R.η ≤ 1 / 2) ∧
          BandStageMapS ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ_exec σ hσ0 hσ_lt H Λ₀ C_ρ₀ C₁ C₀ K
            C_D Cθ := by
  have hN : 1 ≤ 4096 := by norm_num
  have hAp : 0 ≤ aPass3 Cin := by linarith [aPass3_ge_one hCin]
  obtain ⟨q₀, h1, h2, hG⟩ := GapA.mkMultiscale_gronwall ha hab hb 4096 hN (cPre3 a b CH Cin)
    (schedC Freedman.BPar)
  refine ⟨q₀, h1, h2, fun q hq_lo hq_lt1 hq => ⟨hG q hq_lo hq_lt1 hq, ?_, ?_⟩⟩
  · exact OrdinaryTile.GapACond.uniformTileThresholdsM_of_gronwall ha hab hb q hq_lo hq_lt1 4096 hN _ _ _ _
      (by unfold Freedman.BPar; norm_num) (cPre3_ge_one ha hab hb hCH hCin) (aPass3_ge_one hCin)
      (one_le_schedC _) (hG q hq_lo hq_lt1 hq)
  intro B0 Λ₀ C_ρ₀ C₁ C_out hΛ₀ hCρ₀ hC₁
  have hq0 : 0 < q := by linarith
  obtain ⟨C₀, K, C_b, C_D, g1, g2, g3, g4, hrest⟩ :=
    exists_after_qS ha hab hb q hq_lo hq_lt1 4096 hN B0 hΛ₀ hCρ₀ hC₁
  refine ⟨C₀, K, C_b, C_D, g1, g2, g3, g4, fun Cx C₀' C_D' => ?_⟩
  obtain ⟨Cθ, k1, k2, k3, k4, hrest⟩ := hrest Cx
  refine ⟨Cθ, k1, k2, k3, k4, fun ℓ Ex hℓ hEx => ?_⟩
  set P₀ := bandRef ha hab hb q hq_lo hq_lt1 4096 hN with hP₀
  have hκ0 : 0 ≤ kappaMid q := by
    have := Real.rpow_nonneg hq0.le (1 - Freedman.deltaPar); unfold kappaMid; positivity
  obtain ⟨t₀, ht₀, -, hrows⟩ := GapCRow.exists_commit_thresh P₀ (C_out := C_out) (C₀ := C₀') (C_D := C_D')
    hκ0 (kappaMid_lt hq0 hq_lt1) (rhoMid_lt P₀).2
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ t₀ :=
    Filter.mem_of_superset (Ioc_mem_nhdsGT ht₀) fun _ h => h.2
  obtain ⟨σ_exec, m1, m2, m3, hfin⟩ := hrest ℓ _ hℓ (hEx.and (hle.and
    ((passConst_band ha hab hb hCH hCin hAp).and (rowCaps_small (parB ha hab hb hAp) hCH hCin))))
  refine ⟨σ_exec, m1, m2, m3, fun σ hσ0 hσ_lt H => ?_⟩
  obtain ⟨F, hmap⟩ := hfin σ hσ0 hσ_lt H
  refine ⟨{ F with extra := fun s => (F.extra s).1 }, fun s => ?_, fun s => ?_, hmap⟩
  · exact hrows _ (numEq_band ha hab hb q hq_lo hq_lt1 4096 hN σ_exec σ hσ0 hσ_lt) _ (H.clock_pos s)
      (F.extra s).2.1
  · have h : H.clock s ∈ Clk := ⟨H.clock_pos s, H.clock_le_one s⟩
    obtain ⟨n1, n2⟩ := (F.extra s).2.2.1 h
    obtain ⟨n3, n4, n5, n6⟩ := (F.extra s).2.2.2 h
    exact ⟨h, n1, n2, n3, n4, n5, n6⟩

/-- **Joint satisfiability of all named numeric conditions.** One choice of the constants in the order
of `exists_constants3S`, and one `σ_exec > 0`, such that for all `σ < σ_exec` and every horizon the
conditions of the buffers, the geometry, the heat trials (`Facts3`), the commit rows (`CommitClock`),
the tiles, the row induction and the form estimate (`SweepFacts3`) hold, and the stage map of the
execution follows from
`GapLoc.StageInS`. `Ex` and `ℓ` remain free for conditions not known here. -/
theorem exists_constants3_runS {a b : ℝ} (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {CH Cin : ℝ}
    (hCH : 0 ≤ CH) (hCin : 0 ≤ Cin) :
    ∃ q₀ : ℝ, 3 / 4 < q₀ ∧ q₀ < 1 ∧ ∀ (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1), q₀ ≤ q →
      (∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b),
        let P := mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ hσ0 hσ_lt
        OrdinaryTile.scalarCwS (cPre3 a b CH Cin) P.c_r P.C_r P.c_A P.C_A *
          (22 + Real.log (schedC Freedman.BPar)) * P.w < P.d_col / 4) ∧
      ∀ (B0 : ℕ) (Λ₀ C_ρ₀ C₁ C_out R₀ R η κ : ℝ), 0 ≤ Λ₀ → 0 ≤ C_ρ₀ → 0 ≤ C₁ → 0 ≤ R₀ →
        R₀ + 1 ≤ R → 0 < η → η ≤ 1 / 16 → 0 < κ →
      ∃ C₀ K C_b C_D : ℝ, 1 ≤ C₀ ∧ 0 < K ∧ 1 ≤ C_b ∧ 0 ≤ C_D ∧
      ∀ Cx C₀' C_D' : ℝ, ∃ Cθ : ℝ, 0 < Cθ ∧ C_b ≤ Cθ ∧ Cx ≤ Cθ ∧ 8 ≤ Cθ * Real.sqrt q ∧
      ∀ (ℓ : ℝ) (Ex : ℝ → Prop), 0 < ℓ → (∀ᶠ t in 𝓝[>] (0 : ℝ), Ex t) →
      ∃ σ_exec : ℝ, 0 < σ_exec ∧
        σ_exec ≤ GapB.heatSigmaExec ha hab hb q hq_lo hq_lt1 4096 (by norm_num) B0 ∧
        σ_exec ≤ GapC.geoSigma q (60 * (Freedman.BPar : ℝ)) (GapC.Geo.swCord Freedman.BPar 4096)
          (GapC.Geo.swSep q) ∧
        ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
          (H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ_exec σ hσ0 hσ_lt)),
          Facts3 H (incl3 ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ_exec σ hσ0 hσ_lt)
            (profile3 q hq_lo hq_lt1 exp3_pos) B0 Cθ (C₁ + 1) ℓ Ex ∧
          (∀ s, CommitClock (bandP ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ_exec σ hσ0 hσ_lt)
            C_out C₀' C_D' (H.clock s)) ∧
          SweepFacts3 H (parB3 ha hab hb hCin) hCH hCin (cPre3 a b CH Cin) (aPass3 Cin) R₀ R η κ ∧
          BandStageMapS ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ_exec σ hσ0 hσ_lt H Λ₀ C_ρ₀ C₁ C₀ K
            C_D Cθ := by
  obtain ⟨q₀, h1, h2, h⟩ := exists_constants3S ha hab hb hCH hCin
  refine ⟨q₀, h1, h2, fun q hq_lo hq_lt1 hq => ?_⟩
  obtain ⟨hG, ⟨t₁, l₁, ht₁, hl₁, hT⟩, h⟩ := h q hq_lo hq_lt1 hq
  refine ⟨hG, fun B0 Λ₀ C_ρ₀ C₁ C_out R₀ R η κ k1 k2 k3 k4 k5 k6 k7 k9 => ?_⟩
  obtain ⟨C₀, K, C_b, C_D, g1, g2, g3, g4, h⟩ := h B0 Λ₀ C_ρ₀ C₁ C_out k1 k2 k3
  refine ⟨C₀, K, C_b, C_D, g1, g2, g3, g4, fun Cx C₀' C_D' => ?_⟩
  obtain ⟨Cθ, m1, m2, m3, m4, h⟩ := h Cx C₀' C_D'
  refine ⟨Cθ, m1, m2, m3, m4, fun ℓ Ex hℓ hEx => ?_⟩
  obtain ⟨l₂, hl₂, E₂, hE₂, hS⟩ := exists_tile_small Freedman.BPar (A := aPass3 Cin) (C0 := 2 + 3)
    (by linarith [aPass3_ge_one hCin]) (by norm_num) k4 k5 k6 k7
  have hCr := CrB_nn
  obtain ⟨δ, hδ, hsite⟩ := exists_site_thresh (Cr := CrB + 1) (m := 1 / 2) (by linarith) (by norm_num) k9
  obtain ⟨t₃, ht₃, hrc⟩ := GapAJoin.exists_rowClock q _ 4096 (by linarith) hq_lt1
    (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)).hd_col_pos
  obtain ⟨t₂, ht₂, -, hrow⟩ := row_small (parB3 ha hab hb hCin) hCH hCin
  have small : ∀ {x : ℝ}, 0 < x → ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ x := fun hx =>
    Filter.mem_of_superset (Ioc_mem_nhdsGT hx) fun _ h => h.2
  obtain ⟨σ_exec, n1, n2, n3, h⟩ := h (min ℓ (min l₁ (min l₂ (min δ (1 / (4 * (CrB + 1))))))) _
    (lt_min hℓ (lt_min hl₁ (lt_min hl₂ (lt_min hδ (by positivity)))))
    (hEx.and ((small ht₁).and (hE₂.and ((small ht₂).and ((small ht₃).and hsite)))))
  refine ⟨σ_exec, n1, n2, n3, fun σ hσ0 hσ_lt H => ?_⟩
  obtain ⟨F, hc, hr, hm⟩ := h σ hσ0 hσ_lt H
  have L := F.lam_le
  have L1 := L.trans (min_le_right _ _)
  have L2 := L1.trans (min_le_right _ _)
  obtain ⟨s1, s2, s3⟩ := hS _ rfl rfl rfl H (L2.trans (min_le_left _ _)) fun s => (F.extra s).2.2.1
  refine ⟨{ F with lam_le := L.trans (min_le_left _ _), extra := fun s => (F.extra s).1 }, hc, ?_, hm⟩
  have L3 := L2.trans (min_le_right _ _)
  have L4 : 4 * H.lam * (CrB + 1) ≤ 1 := by
    have := L3.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  refine ⟨?_, s1, s2, fun T hB => s3 T hB, fun s => ?_,
    fun s => hrc _ _ rfl rfl rfl (H.clock_pos s) (F.extra s).2.2.2.2.1, ?_, L4,
    fun s => (F.extra s).2.2.2.2.2 H.lam (OrdinaryTile.GapAPre.lam_nonneg H) (L3.trans (min_le_left _ _))⟩
  · intro _ s l T st0 sg b1 b2 b3 b4 b5
    exact hT σ hσ0 (hσ_lt.trans_le (min_le_right _ _)) T st0 sg b1 b2 b3 (F.extra s).2.1
      (L1.trans (min_le_left _ _)) b4 b5
  · obtain ⟨h, r1, r2, -⟩ := hr s
    exact ⟨h, hrow ⟨_, h⟩ (F.extra s).2.2.2.1, r1, r2⟩
  · have := mul_nonneg (OrdinaryTile.GapAPre.lam_nonneg H) hCr
    linarith [OrdinaryTile.GapAPre.lam_nonneg H]

end

end Anderson3D.FullAssemblyRepaired3
