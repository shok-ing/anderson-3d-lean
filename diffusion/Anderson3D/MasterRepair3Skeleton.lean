import Anderson3D.MasterRepair3ConstantsS
import Anderson3D.GapLocFirstRun
import Anderson3D.GapCCorePrecEnd
import Anderson3D.MasterRepair3Guard
import Anderson3D.GapAExec2StoredRun
import Anderson3D.GapASchedLink4
import Anderson3D.GapBIn24
import Anderson3D.GapCCoreJoin
import Anderson3D.GapAJoinBand
import Anderson3D.GapASchedLink5
import Anderson3D.GapCGlueNum
import Anderson3D.GapCGluePin

/-!
# Two-level assembly: the instance

`Consts3` : one choice of all constants of the assembly, with every smallness condition proved below
`σ_exec`. It contains numbers and numeric facts only; `exists_consts3` proves that such a choice exists
(joint satisfiability).

`Hz` : one horizon of the band with these constants. Every object of the run at a horizon is concrete:
the schedule `sched` with its private space, the stored run `schedRunLoc`, the execution `storedExec`,
the commit family `commitFamilyA` at the node cuts of the stored run, the heat inputs at the same nodes.

`anderson3d_pure_AC_skeleton` : the target theorem from the inputs of the parts. Each is a separate hypothesis on
the stored run of the horizon. The clauses for an entering family ask only about families with the buffered
predicate of this run, whose records are those of the stored run (`RecQ`).
-/

namespace Anderson3D.FullAssemblyRepaired3

open scoped BigOperators
open MeasureTheory
open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.Stage0Discharge Anderson3D.StageTrans Anderson3D.Operator
open Anderson3D.Multiscale Anderson3D.GapALegal Anderson3D.GapAReset2 Anderson3D.Buf0
open Anderson3D.Multiscale.MasterRepair3 (FamPred FamRegular FamCommit)
open Anderson3D.FullAssemblyRepaired (bandP)
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open Anderson3D.GapCCore (CoreConsts CoreNumA StoredReset commitFamilyA extraCuts coreRad)
open Anderson3D.GapBIn (HeatRunSmall cOut radT corePre coreHeatInputs coreHeatContract coreClearingRule
  postSweepReplay_sched runNode_sub_swNode PostSweepReplay swNode)
open AndersonTools

noncomputable section

/-! ## 1. The constants -/

variable {a b : ℝ}

/-- The clock conditions of the commit rows. -/
def CommitSmall {P : ScaleParams} (H : HorizonConfig P) : Prop :=
  ∀ s, HeatExec.HeatEntryClockOK P (H.clock s) ∧ GapCRow.RowSmall P (H.clock s) ∧
    GapCRow.RowTail P (H.clock s)

/-- **What `GapAJoin.band_sweepEnd` proves** for the constants `Cx`, `t₀` it returns: the input
`sweepEnd` of the first reset follows from `JoinIn`. -/
def JoinThm (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q) (hq_lt1 : q < 1)
    (C_e C₀ C_D Cx t₀ : ℝ) : Prop :=
  ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < stage0SigmaThresh a b),
    let P := mkMultiscaleScaleParams ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ hσ0 hσ_lt
    ∀ (H : HorizonConfig P), H.clock 0 ≤ t₀ →
      ∀ (I : Incl P) (π : Par) (C_ord c_o α Cθ : ℝ) (PrivCoord : Type) (PrivVal : PrivCoord → Type)
        (Qx : FamPred H PrivCoord PrivVal) (D : ExecDataM P H PrivCoord PrivVal)
        (ω : FullOmega H.L H.m PrivCoord PrivVal) (s : Fin H.m)
        (st_in : ℝ → GlobalStageState H.L) (prevCuts : Finset ℝ),
        α ≤ Freedman.aStarPar / 2 → Cx ≤ Cθ → 8 ≤ Cθ * Real.sqrt q →
        SigmaSmall P H π → AllRooms P H I π s (budget3 H α Cθ s) →
        GapCLegal.InstallNumerics P H (GapCLegal.stdScales H C_ord c_o) →
        SchedOK D ω s → bufC I π C_ord c_o (ExtraQ π Qx) s ω st_in prevCuts →
        (∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
          TrialsCommitted (D.sched s) ω (D.dec ω s st_in E) (st_in E)) →
        (∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
          GapAJoin.JoinIn (D.sched s) ω (D.dec ω s st_in E) (st_in E) (GapCLegal.stdScales H C_ord c_o)
            (P.C_r + P.C_r / P.c_A) ((BfSplice P H I π s).C_broad s)
            (C_e * GapAJoin.formClk (H.clock s))) →
        ∀ E ∈ Set.Ioo P.u P.v, E ∉ (execCutsM D ω s st_in prevCuts : Set ℝ) →
          Nonempty (SweepEndIn P H I π (GapCLegal.stdScales H C_ord c_o) s (st_in E)
            (execSweepStateM D ω s st_in E) (GapAJoin.coreMG GapAJoin.joinΛ P.c_A P.C_r) GapAJoin.joinΛ
            (P.C_r + P.C_r / P.c_A) (kappaSw q)
            (rhoMid P - GapALegalForm.capGain P.w P.ρ_shift / 4) (10 * C_e) C₀ C_D (budget3 H α Cθ s))

/-- **One choice of all constants**, with the numeric facts below `σ_exec` for every horizon. -/
structure Consts3 (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) where
  /-- Caps of the entering rows. -/
  CH : ℝ
  Cin : ℝ
  hCH : 0 ≤ CH
  hCin : 0 ≤ Cin
  q : ℝ
  hq_lo : 3 / 4 < q
  hq_lt1 : q < 1
  /-- Cap of the heat cascades. -/
  B0 : ℕ
  hBR : Freedman.BPar ≤ B0
  /-- Constant of the clearing decision. -/
  C₅ : ℝ
  h5 : 1 / 5 ≤ C₅
  /-- Constant of the form errors at the sweep end. -/
  C_e : ℝ
  hC_e : 0 ≤ C_e
  /-- Constants of the first reset. -/
  C₀ : ℝ
  Kr : ℝ
  C_D : ℝ
  /-- Constants of the commit core. -/
  Kc : ℝ
  t₀ : ℝ
  /-- Constants of the input of the first reset. -/
  Cj : ℝ
  tj : ℝ
  /-- Budget constant. -/
  Cθ : ℝ
  hCθ : 0 < Cθ
  hCj : Cj ≤ Cθ
  h8 : 8 ≤ Cθ * Real.sqrt q
  /-- Boxes of the tiles and of the form estimate. -/
  R₀ : ℝ
  R : ℝ
  η : ℝ
  κ : ℝ
  /-- Constants of the sweep contract. -/
  KS : GapA.SweepConsts
  hc1 : KS.c_fail ≤ 1
  hγ : KS.γ_fail ≤ HeatDynamics.heatFailExp
  hχ : 6 * ((Freedman.BPar : ℝ) + 1) ≤ KS.C_chi
  hu : 6 * ((Freedman.BPar : ℝ) + 1) ≤ KS.C_u
  /-- Free conditions on `λ` and on the clock. -/
  ℓ : ℝ
  Ex : ℝ → Prop
  σ_exec : ℝ
  hσ_pos : 0 < σ_exec
  hσ_heat : σ_exec ≤ GapB.heatSigmaExec ha hab hb q hq_lo hq_lt1 4096 (by norm_num) B0
  hσ_geo : σ_exec ≤ GapC.geoSigma q (60 * (Freedman.BPar : ℝ)) (GapC.Geo.swCord Freedman.BPar 4096)
    (GapC.Geo.swSep q)
  core : ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b)),
    CoreConsts (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num))
      (cOut (bandP ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ_exec σ hσ0 hσ_lt) C₅) (10 * C_e + 1) Kc Cθ t₀
  join : JoinThm ha hab hb q hq_lo hq_lt1 C_e C₀ C_D Cj tj
  num : ∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ_lt : σ < min σ_exec (stage0SigmaThresh a b))
    (H : HorizonConfig (bandP ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ_exec σ hσ0 hσ_lt)),
    Facts3 H (incl3 ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ_exec σ hσ0 hσ_lt)
      (profile3 q hq_lo hq_lt1 exp3_pos) B0 Cθ (10 * C_e + 1) ℓ
      (fun t => Ex t ∧ t ≤ t₀ ∧ t ≤ tj ∧ t ≤ radT Freedman.BPar 4096 q) ∧
    CommitSmall H ∧
    SweepFacts3 H (parB3 ha hab hb hCin) hCH hCin (cPre3 a b CH Cin) (aPass3 Cin) R₀ R η κ ∧
    BandStageMapS ha hab hb q hq_lo hq_lt1 4096 (by norm_num) σ_exec σ hσ0 hσ_lt H GapAJoin.joinΛ
      (CrB + CrB / (1 / 2)) (10 * C_e) C₀ Kr C_D Cθ

/-- **`CoreConsts` at the reference parameters**, for all large `Cθ`. -/
theorem exists_core_band (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) (q : ℝ) (hq_lo : 3 / 4 < q)
    (hq_lt1 : q < 1) (Nc : ℕ) (hNc : 1 ≤ Nc) {C C₁ : ℝ} (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) :
    ∃ K Cθ₀ t₀ : ℝ, 0 < t₀ ∧ ∀ Cθ, Cθ₀ ≤ Cθ → CoreConsts (bandRef ha hab hb q hq_lo hq_lt1 Nc hNc)
      (cOut (bandRef ha hab hb q hq_lo hq_lt1 Nc hNc) C) C₁ K Cθ t₀ := by
  set P₀ := bandRef ha hab hb q hq_lo hq_lt1 Nc hNc
  have hgap : stage0Csharp (bandDelta P₀.u P₀.v) < P₀.C_sharp := by
    have h := stage0Csharp_pos (bandDelta_pos P₀.hu_gt P₀.hv_lt)
    change _ < 2 * stage0Csharp (bandDelta P₀.u P₀.v)
    linarith
  have hCo : 0 ≤ cOut P₀ C := (by linarith : (0 : ℝ) ≤ 2 * (5 / 4 * C) + 8).trans (le_max_left _ _)
  obtain ⟨K, -, Cθ₀, -, t₀, ht₀, -, h⟩ := GapCCore.exists_coreConsts P₀ hCo hC₁ hgap
  refine ⟨K, Cθ₀, t₀, ht₀, fun Cθ hCθ => ?_⟩
  intro P hP H I π s η st V F leaf ε₀ hcl R hfr hTT hbuf hroom hR hε
  refine h P hP H I π s η st V F leaf ε₀ hcl R hfr hTT hbuf hroom hR (le_trans ?_ hε)
  have ht : st.t = H.clock (s + 1) := by rw [hbuf.legal.t_eq, hbuf.stage_eq]
  refine mul_le_mul_of_nonneg_right hCθ (mul_nonneg (Real.rpow_nonneg ?_ _) (Real.log_nonneg ?_))
  · rw [ht]; exact (H.clock_pos _).le
  · rw [ht, le_div_iff₀ (H.clock_pos _)]; linarith [H.clock_le_one (s + 1)]

/-- **The constants exist**, for any choice of the earlier ones in the order of `exists_constants3`. `Cx`
(a lower bound for `Cθ`), `ℓ` and `Ex` may depend on the constants fixed before them. -/
theorem exists_consts3 (ha : -6 < a) (hab : a ≤ b) (hb : b < 6) {CH Cin : ℝ} (hCH : 0 ≤ CH)
    (hCin : 0 ≤ Cin) :
    ∃ q₀ : ℝ, 3 / 4 < q₀ ∧ q₀ < 1 ∧ ∀ (q : ℝ) (_ : 3 / 4 < q) (_ : q < 1), q₀ ≤ q →
      ∀ (B0 : ℕ) (C₅ C_e R₀ R η κ : ℝ) (KS : GapA.SweepConsts), Freedman.BPar ≤ B0 →
        1 / 5 ≤ C₅ → 0 ≤ C_e → 0 ≤ R₀ → R₀ + 1 ≤ R → 0 < η → η ≤ 1 / 16 → 0 < κ →
        KS.c_fail ≤ 1 → KS.γ_fail ≤ HeatDynamics.heatFailExp →
        6 * ((Freedman.BPar : ℝ) + 1) ≤ KS.C_chi → 6 * ((Freedman.BPar : ℝ) + 1) ≤ KS.C_u →
        ∀ (Cx : ℝ → ℝ → ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ → ℝ → ℝ) (Ex : ℝ → ℝ → ℝ → ℝ → ℝ → Prop),
          (∀ x y z w, 0 < ℓ x y z w) → (∀ x y z w, ∀ᶠ t in 𝓝[>] (0 : ℝ), Ex x y z w t) →
          ∃ k : Consts3 ha hab hb, k.CH = CH ∧ k.Cin = Cin ∧ k.q = q ∧ k.B0 = B0 ∧ k.C₅ = C₅ ∧
            k.C_e = C_e ∧ k.R₀ = R₀ ∧ k.R = R ∧ k.η = η ∧ k.κ = κ ∧
            k.KS = KS ∧ Cx k.C₀ k.Kr k.C_D ≤ k.Cθ ∧ k.ℓ = ℓ k.C₀ k.Kr k.C_D k.Cθ ∧
            k.Ex = Ex k.C₀ k.Kr k.C_D k.Cθ := by
  obtain ⟨q₀, h1, h2, h⟩ := exists_constants3_runS ha hab hb hCH hCin
  refine ⟨q₀, h1, h2, fun q hq_lo hq_lt1 hq => ?_⟩
  obtain ⟨-, h⟩ := h q hq_lo hq_lt1 hq
  intro B0 C₅ C_e R₀ R η κ KS n1 n2 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 Cx ℓ Ex hℓ hEx
  obtain ⟨Kc, Cθ₀, t₀, ht₀, hcore⟩ := exists_core_band ha hab hb q hq_lo hq_lt1 4096 (by norm_num)
    (by linarith : 0 ≤ C₅) (by linarith : 0 ≤ 10 * C_e + 1)
  obtain ⟨C₀, Kr, C_b, C_D, hC₀, -, -, hCD, h⟩ := h B0 GapAJoin.joinΛ (CrB + CrB / (1 / 2)) (10 * C_e) 0
    R₀ R η κ (by unfold GapAJoin.joinΛ; norm_num) (by linarith [CrB_nn]) (by linarith) n6 n7 n8 n9 n10
  obtain ⟨Cj, tj, -, htj, hj⟩ := GapAJoin.band_sweepEnd ha hab hb q hq_lo hq_lt1 4096 (by norm_num) C_e C₀
    C_D n5 hC₀ hCD
  obtain ⟨Cθ, m1, -, m3, m4, h⟩ := h (max (max Cθ₀ Cj) (Cx C₀ Kr C_D)) 0 0
  have m5 := (le_max_left _ _).trans m3
  have small : ∀ {x : ℝ}, 0 < x → ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ x := fun hx =>
    Filter.mem_of_superset (Ioc_mem_nhdsGT hx) fun _ h => h.2
  obtain ⟨σ_exec, g1, g2, g3, h⟩ := h (ℓ C₀ Kr C_D Cθ)
    (fun t => Ex C₀ Kr C_D Cθ t ∧ t ≤ t₀ ∧ t ≤ tj ∧ t ≤ radT Freedman.BPar 4096 q) (hℓ _ _ _ _)
    ((hEx _ _ _ _).and ((small ht₀).and ((small htj).and
      (small (GapBIn.radT_pos (bandRef ha hab hb q hq_lo hq_lt1 4096 (by norm_num)) _ _)))))
  exact ⟨{ CH := CH, Cin := Cin, hCH := hCH, hCin := hCin, q := q, hq_lo := hq_lo, hq_lt1 := hq_lt1,
           B0 := B0, hBR := n1, C₅ := C₅, h5 := n2, C_e := C_e, hC_e := n5, Cj := Cj, tj := tj,
           hCj := (le_max_right _ _).trans m5, h8 := m4, join := hj,
           C₀ := C₀, Kr := Kr, C_D := C_D, Kc := Kc, t₀ := t₀, Cθ := Cθ, hCθ := m1,
           R₀ := R₀, R := R, η := η, κ := κ, KS := KS, hc1 := n11, hγ := n12, hχ := n13, hu := n14,
           ℓ := ℓ C₀ Kr C_D Cθ, Ex := Ex C₀ Kr C_D Cθ, σ_exec := σ_exec, hσ_pos := g1,
           hσ_heat := g2, hσ_geo := g3
           core := fun σ hσ0 hσ_lt => hcore Cθ ((le_max_left _ _).trans m5)
           num := fun σ hσ0 hσ_lt H => by
             obtain ⟨F, hc, hs, hm⟩ := h σ hσ0 hσ_lt H
             exact ⟨F, fun s => ⟨(hc s).1, (hc s).2.1, (hc s).2.2.1⟩, hs, hm⟩ },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (le_max_right _ _).trans m3, rfl, rfl⟩

/-- **Soundness of the stored decisions** at the exact states, for the entering families of `B`. -/
def SoundFor {P : ScaleParams} {H : HorizonConfig P} {X : Type} {V : X → Type} [Fintype X]
    [DecidableEq X] [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)] {P_priv : Replay.FiniteProductSpace X V}
    {privSite : X → Torus3D H.L} {I : SchedInp P H} {F : SeedFam P_priv I privSite} {A_pass : ℝ}
    (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (K : ℝ) (B : FamPred H X V) : Prop :=
  ∀ ω (s : Fin H.m) st_in prevCuts, B s ω st_in prevCuts → ∀ E ∈ Ioo P.u P.v,
    E ∉ (execCutsM (storedExec RL (stdRad H K ·.val)) ω s st_in prevCuts : Set ℝ) →
    SoundPrefixes (sched F A_pass stageSign s) ω
      (sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E) (st_in E)

/-- **Retry**: the retry of a rejected tile fails with probability below one. -/
def RetryFor {P : ScaleParams} {H : HorizonConfig P} {X : Type} {V : X → Type} [Fintype X]
    [DecidableEq X] [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)] {P_priv : Replay.FiniteProductSpace X V}
    {privSite : X → Torus3D H.L} {I : SchedInp P H} {F : SeedFam P_priv I privSite} {A_pass : ℝ}
    (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (K : ℝ) (B : FamPred H X V) : Prop :=
  ∀ ω (s : Fin H.m) st_in prevCuts, B s ω st_in prevCuts → ∀ E ∈ Ioo P.u P.v,
    E ∉ (execCutsM (storedExec RL (stdRad H K ·.val)) ω s st_in prevCuts : Set ℝ) →
    let sc := sched F A_pass stageSign s
    let d := sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E
    ∀ j (hj : j < sc.order.length), (d sc.order[j]).accept = false →
      (OrdinaryTile.tileP (sc.retryCfg sc.order[j])).eventProb
        (trialFailM (sc.retryCfg sc.order[j])
          (rollbackM sc (prefixAccM sc ω d (st_in E) j) sc.order[j])
          (prefixAccM sc ω d (st_in E) j).mass
          (sc.signOf (rollbackM sc (prefixAccM sc ω d (st_in E) j) sc.order[j])) sc.A_pass) < 1

/-- The trials of the stored run are committed. -/
lemma committed_rows {P : ScaleParams} {H : HorizonConfig P} {X : Type} {V : X → Type} [Fintype X]
    [DecidableEq X] [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)] {P_priv : Replay.FiniteProductSpace X V}
    {privSite : X → Torus3D H.L} {I : SchedInp P H} {F : SeedFam P_priv I privSite} {A_pass : ℝ}
    {RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s} {K : ℝ}
    {ω : FullOmega H.L H.m X V} {s : Fin H.m} {st_in : ℝ → GlobalStageState H.L} {E : ℝ}
    (h1 : SoundPrefixes (sched F A_pass stageSign s) ω
      (sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E) (st_in E))
    (h2 : let sc := sched F A_pass stageSign s
      let d := sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E
      ∀ j (hj : j < sc.order.length), (d sc.order[j]).accept = false →
        (OrdinaryTile.tileP (sc.retryCfg sc.order[j])).eventProb
          (trialFailM (sc.retryCfg sc.order[j])
            (rollbackM sc (prefixAccM sc ω d (st_in E) j) sc.order[j])
            (prefixAccM sc ω d (st_in E) j).mass
            (sc.signOf (rollbackM sc (prefixAccM sc ω d (st_in E) j) sc.order[j])) sc.A_pass) < 1) :
    TrialsCommitted ((storedExec RL (stdRad H K ·.val)).sched s) ω
      ((storedExec RL (stdRad H K ·.val)).dec ω s st_in E) (st_in E) :=
  committed_of_sound (schedOK_stored ω s) h1 h2

/-- **Exports at the sweep end** for the entering families of the predicate `B`. -/
def JoinFor {P : ScaleParams} {H : HorizonConfig P} {X : Type} {V : X → Type} [Fintype X]
    [DecidableEq X] [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)] {P_priv : Replay.FiniteProductSpace X V}
    {privSite : X → Torus3D H.L} {I : SchedInp P H} {F : SeedFam P_priv I privSite} {A_pass : ℝ}
    (RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s) (K : ℝ) (B : FamPred H X V)
    (Sc : GapCLegal.InstallScales) (Cρ : ℝ) (Cb f : ℕ → ℝ) : Prop :=
  ∀ ω (s : Fin H.m) st_in prevCuts, B s ω st_in prevCuts → ∀ E ∈ Ioo P.u P.v,
    E ∉ (execCutsM (storedExec RL (stdRad H K ·.val)) ω s st_in prevCuts : Set ℝ) →
    GapAJoin.JoinIn ((storedExec RL (stdRad H K ·.val)).sched s) ω
      ((storedExec RL (stdRad H K ·.val)).dec ω s st_in E) (st_in E) Sc Cρ (Cb s) (f s)

/-- The sweep state of `storedB2` is the end of the mass-aware sweep with the stored decisions. -/
lemma storedB2_sweepState {P : ScaleParams} {H : HorizonConfig P} {X : Type} {V : X → Type} [Fintype X]
    [DecidableEq X] [∀ c, Fintype (V c)] [∀ c, DecidableEq (V c)] {P_priv : Replay.FiniteProductSpace X V}
    {privSite : X → Torus3D H.L} {I : SchedInp P H} {F : SeedFam P_priv I privSite} {A_pass : ℝ}
    {RL : RunLoc fun s : Fin H.m => sched F A_pass stageSign s} {K : ℝ} {Ic : Incl P} {π : Par}
    {C_ord c_o C₁ : ℝ} {Qf Qfm : FamPred H X V} {KS : GapA.SweepConsts} (hD : RunLocOK RL P.u P.v)
    (hmap : StageMap Ic π C_ord c_o C₁ (recAnd RL Qf) (recAndM RL Qfm) (storedExec RL (stdRad H K ·.val)))
    (hC₁ : 0 < C₁) (hclk : H.clock 0 ≤ sharpClock P.q C₁)
    (hx : ∀ s : Fin H.m, ¬ s.val + 1 ≤ H.J_clear → ∀ ω st cuts, Qfm (s.val + 1) ω st cuts →
      Qf (s.val + 1) ω st cuts)
    (cellBound : FullOmega H.L H.m X V → Fin H.m → ℕ) (G : SweepDagData P H P_priv privSite KS)
    (ω : FullOmega H.L H.m X V) (s : Fin H.m) (st : ℝ → GlobalStageState H.L) (cuts : Finset ℝ)
    (hleg) (hb) (E : ℝ) :
    (storedB2 hD hmap hC₁ hclk hx cellBound G).sweepState ω s st cuts hleg hb E =
      sweepEndM (sched F A_pass stageSign s) ω
        (sweepDec (RL.sweep s) P.u P.v ω (runPair RL P.u P.v ω s.val) E) (st E) := rfl

/-! ## 2. One horizon -/

variable {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- A disorder below the threshold, a horizon and the clock condition of the stage-0 datum. -/
structure Hz (k : Consts3 ha hab hb) where
  σ : ℝ
  hσ0 : 0 < σ
  hσ_lt : σ < min k.σ_exec (stage0SigmaThresh a b)
  H : HorizonConfig (bandP ha hab hb k.q k.hq_lo k.hq_lt1 4096 (by norm_num) k.σ_exec σ hσ0 hσ_lt)
  ht0 : H.clock 0 ≤ stage0TimeThresh (bandDelta (bandU a b) (bandV a b))

variable {k : Consts3 ha hab hb}

namespace Hz

variable (z : Hz k)

/-- Parameters of the band. -/
abbrev P : ScaleParams :=
  bandP ha hab hb k.q k.hq_lo k.hq_lt1 4096 (by norm_num) k.σ_exec z.σ z.hσ0 z.hσ_lt

/-- Inclusions of the buffers. -/
abbrev Ic : Buf0.Incl z.P := incl3 ha hab hb k.q k.hq_lo k.hq_lt1 4096 (by norm_num) k.σ_exec z.σ z.hσ0 z.hσ_lt

/-- The canonical stage-0 datum. -/
abbrev S0 : Stage0StartData z.P z.H :=
  bandS0 ha hab hb k.q k.hq_lo k.hq_lt1 4096 (by norm_num) k.σ_exec z.σ z.hσ0 z.hσ_lt z.H z.ht0

/-- The schedule, with `B = BPar`. -/
def I : SchedInp z.P z.H where
  hNc := le_of_eq (by norm_num [schedNc] : schedNc = 4096)
  B := Freedman.BPar
  hB := by unfold Freedman.BPar; norm_num
  o := fun _ => 0

/-- Samples. -/
abbrev Om : Type := FullOmega z.H.L z.H.m (PrivIx z.I) (PrivV z.I)

end Hz

/-- Buffer profile. -/
abbrev Consts3.π (k : Consts3 ha hab hb) : Buf0.Par := profile3 k.q k.hq_lo k.hq_lt1 exp3_pos

section Run

variable (z : Hz k) (T : StoredData z.I)

/-- **The stored run** of the horizon. `T`: cuts of the tiles and the two stored resets. -/
abbrev RL3 : RunLoc fun s : Fin z.H.m => sched (privFam z.I) (aPass3 k.Cin) stageSign s :=
  schedRunLoc (privFam z.I) (aPass3 k.Cin) k.B0 k.C₅ T z.S0

/-- The execution which follows the stored run. -/
abbrev Ex3 : ExecDataM z.P z.H (PrivIx z.I) (PrivV z.I) := storedExec (RL3 z T) (stdRad z.H k.Kr ·.val)

/-- **Pin**: off its cuts the family at a stage boundary is the exact run. -/
abbrev Pin3 : FamPred z.H (PrivIx z.I) (PrivV z.I) :=
  Pin (RL3 z T) z.S0 (stdRad z.H k.Kr ·.val) (coreRad z.H k.Kc ·.val)

/-- The same after the sweep and the first reset. -/
abbrev PinM3 : FamPred z.H (PrivIx z.I) (PrivV z.I) :=
  PinM (RL3 z T) z.S0 (stdRad z.H k.Kr ·.val) (coreRad z.H k.Kc ·.val)

/-- The buffered predicate at the stage boundary. -/
abbrev Buf3 : FamPred z.H (PrivIx z.I) (PrivV z.I) :=
  bufC z.Ic k.π (GapC.Geo.swCord Freedman.BPar 4096) (GapC.Geo.swSep k.q)
    (ExtraQ k.π (recAnd (RL3 z T) (Pin3 z T)))

/-- The buffered predicate after the first reset. -/
abbrev BufMid3 : FamPred z.H (PrivIx z.I) (PrivV z.I) :=
  bufMidC z.Ic k.π (GapC.Geo.swCord Freedman.BPar 4096) (GapC.Geo.swSep k.q)
    (ExtraQm k.π (10 * k.C_e + 1) (recAndM (RL3 z T) (PinM3 z T)))

/-! ### The rows -/

/-- **Row: the stored data** depend on their boxes only, and the two resets read within `t^-10`. -/
structure LocalRow : Prop where
  ok : StoredDataOK T
  near1 : ∀ s x, ∀ y ∈ (T.reset1 s).Nb x,
    (ResetGeom.torusL1Dist z.H.L x y : ℝ) ≤ z.H.clock (s.val + 1) ^ (-10 : ℝ)
  near2 : ∀ s x, ∀ y ∈ (T.reset2 s).Nb x,
    (ResetGeom.torusL1Dist z.H.L x y : ℝ) ≤ z.H.clock (s.val + 1) ^ (-10 : ℝ)

/-- **Row: soundness** of the stored tile decisions at the exact states of the sweep. -/
abbrev SoundRow : Prop := SoundFor (RL3 z T) k.Kr (Buf3 z T)

/-- **Row: retry.** The retry of a rejected tile fails with probability below one. -/
abbrev RetryRow : Prop := RetryFor (RL3 z T) k.Kr (Buf3 z T)

/-- **Row: first stored reset**: it is `resetLoc` with a damping constant `c' ≤ c_r` and the constants of
its precision theorem, and the clocks are small for them. The precision `t^5000` is then a theorem. -/
def FirstNearRow : Prop :=
  ∃ c' κr D tr : ℝ, 0 < c' ∧ c' ≤ z.P.c_r ∧ GapCCore.ResetPrecisionC z.P c' κr D tr ∧
    (∀ s : Fin z.H.m, T.reset1 s = resetLoc z.H.L z.H.κ D c' (z.H.clock (s.val + 1))) ∧
    ∀ s, GapCCore.coreEx (k.Cθ + 8) tr κr (z.H.clock s)

/-- **Row: sweep end.** What the row sweep, the form estimate and the installation geometry export:
row constants and tails, conversion constants, energy and kernel records, disjoint tests, no pole. -/
abbrev JoinRow : Prop :=
  JoinFor (RL3 z T) k.Kr (Buf3 z T)
    (GapCLegal.stdScales z.H (GapC.Geo.swCord Freedman.BPar 4096) (GapC.Geo.swSep k.q))
    (z.P.C_r + z.P.C_r / z.P.c_A) (fun s => (BfSplice z.P z.H z.Ic k.π s).C_broad s)
    (fun s => k.C_e * GapAJoin.formClk (z.H.clock s))

/-- **Row: second stored reset**, precision `t^5000`. -/
abbrev SecondNearRow : Prop := GapCCore.SecondNear (RL3 z T) k.B0 k.C₅ k.Kc (BufMid3 z T)

/-- **Row: cuts of the replay graph** for the stored run: `N` is the cut family and `n` its bound. -/
structure DagRow (N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ)
    (n : ReplayNode z.H.L z.P.Nc z.H.m → ℕ) : Prop where
  pos : ∀ v, 1 ≤ n v
  ord : ∀ v : ReplayNode z.H.L z.P.Nc z.H.m, v.isClearingLayer = false →
    Real.log (n v : ℝ) ≤ k.KS.C_ord_cut * (1 + z.H.zClock v.stageIdx)
  heat : ∀ v : ReplayNode z.H.L z.P.Nc z.H.m, v.isClearingLayer = true →
    Real.log (n v : ℝ) ≤ k.KS.C_heat_cut * (1 + z.H.zClock v.stageIdx) ^ 2
  step : ∀ ω v, Replay.cellCount (N ω v) ≤ n v * Replay.cellCount
    (((stageReplayDAG z.H.L z.P.Nc z.H.m (replayStepRadius z.P z.H)).preds v).biUnion (N ω))
  /-- The site cuts after the first reset belong to the node of the preliminary reset. -/
  mid : ∀ ω s x, midCuts (RL3 z T) ω s x ⊆ N ω (.prelimReset s x)
  /-- The cuts of a tile belong to the predecessors of the nodes of its sites. -/
  tile : ∀ ω (s : Fin z.H.m) y, runTileCuts (RL3 z T) ω s ((z.I.grid s).tileOf y) ⊆
    ((stageReplayDAG z.H.L z.P.Nc z.H.m (replayStepRadius z.P z.H)).preds (.prelimReset s y)).biUnion (N ω)

/-- The exact resets of the run, by which the numerical failures are measured. -/
abbrev rst1 : ResetFun z.H := resetRoot (stdRad z.H k.Kr ·.val)
/-- The second one. -/
abbrev rst2 : ResetFun z.H := resetRoot (coreRad z.H k.Kc ·.val)

/-- **Row: soundness on the exact run**, off a finite set `bad ω` of energies. -/
abbrev ExSoundRow (bad : z.Om → Finset ℝ) : Prop :=
  ExSound (RL3 z T) (rst1 z) (rst2 z) (initStageState z.P z.H z.S0) bad

/-- **Row: numerical bound of the first trial** of every tile, conditioned on the coordinates read. -/
abbrev TrialRow (bad : z.Om → Finset ℝ) : Prop :=
  TrialFailBound (P_priv := privSpace z.I) (RL3 z T) (rst1 z) (rst2 z) (initStageState z.P z.H z.S0) bad
    fun s => Real.exp (-k.KS.c_fail * (z.H.clock (s.val + 1)) ^ (-k.KS.γ_fail))

end Run

/-! ## 3. The objects of the run -/

section Objects

variable (z : Hz k)

/-- All numeric facts at the horizon. -/
lemma Hz.facts : Facts3 z.H z.Ic k.π k.B0 k.Cθ (10 * k.C_e + 1) k.ℓ
    (fun t => k.Ex t ∧ t ≤ k.t₀ ∧ t ≤ k.tj ∧ t ≤ radT Freedman.BPar 4096 k.q) :=
  (k.num z.σ z.hσ0 z.hσ_lt z.H).1

/-- Numeric hypotheses of the commit family. -/
lemma Hz.coreNum : CoreNumA (bandRef ha hab hb k.q k.hq_lo k.hq_lt1 4096 (by norm_num)) exp3 k.Cθ k.t₀
    z.H z.Ic k.π (GapC.Geo.swCord Freedman.BPar 4096) (GapC.Geo.swSep k.q) where
  par := GapCCore.parEq_band ha hab hb k.q k.hq_lo k.hq_lt1 4096 (by norm_num) _ _ z.hσ0
    (z.hσ_lt.trans_le (min_le_right _ _))
  clock := (z.facts.extra 0).2.1
  num := z.facts.install
  h4 := z.facts.quarter
  entry := fun s => ((k.num z.σ z.hσ0 z.hσ_lt z.H).2.1 s).1
  small := fun s => ((k.num z.σ z.hσ0 z.hσ_lt z.H).2.1 s).2.1
  tail := fun s => ((k.num z.σ z.hσ0 z.hσ_lt z.H).2.1 s).2.2
  rooms := z.facts.rooms

lemma Consts3.C₁_pos (k : Consts3 ha hab hb) : 0 < 10 * k.C_e + 1 := by linarith [k.hC_e]

variable {z} {T : StoredData z.I}

/-- The sweep end from the exports of its three sides. -/
theorem stageMap3 (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
    (h4 : JoinRow z T) :
    StageMap z.Ic k.π (GapC.Geo.swCord Freedman.BPar 4096) (GapC.Geo.swSep k.q) (10 * k.C_e + 1)
      (recAnd (RL3 z T) (Pin3 z T)) (recAndM (RL3 z T) (PinM3 z T)) (Ex3 z T) := by
  have hD := schedRunLocOK (privFam z.I) (aPass3 k.Cin) k.B0 k.C₅ L.ok z.S0
  obtain ⟨c', κr, D, tr, c0, c1, hP, hrs, hclk⟩ := h3
  refine (k.num z.σ z.hσ0 z.hσ_lt z.H).2.2.2 _ _ _ _ (Ex3 z T) schedOK_stored (fun _ => rfl)
    fun ω s st_in prevCuts hb => ⟨GapLoc.StoredPre.stageInS (Qf := Pin3 z T) hD z.facts.small.sweep c0 c1 hP
      (hrs s) (z.coreNum.entry (s.val + 1)) (GapLoc.start_of_coreEx s (hclk (s.val + 1))) hb
      ⟨h1 ω s st_in prevCuts hb, h2 ω s st_in prevCuts hb, ?_⟩,
      recQm_next hD hb.2.rest.1, pin_sweep hb.2.rest.2⟩
  exact k.join z.σ z.hσ0 (z.hσ_lt.trans_le (min_le_right _ _)) z.H (z.facts.extra 0).2.2.1 z.Ic k.π _ _
    exp3 k.Cθ _ _ _ (Ex3 z T) ω s st_in prevCuts le_rfl k.hCj k.h8 z.facts.small (z.facts.rooms s)
    z.facts.install (schedOK_stored ω s) hb
    (fun E hE hn => committed_rows (h1 ω s st_in prevCuts hb E hE hn)
      (h2 ω s st_in prevCuts hb E hE hn))
    (h4 ω s st_in prevCuts hb)

/-- The sweep radius is below the radius after the first reset. -/
lemma midRad_le (z : Hz k) (s : Fin z.H.m) :
    runRad z.P.Nc (GapBIn.schedRad z.H z.I.B) s.val + (GapBIn.schedRad z.H z.I.B s).sw * z.P.Nc ≤
      z.H.clock (s.val + 1) ^ (-10 : ℝ) +
        midRad 4096 (GapBIn.schedRad z.H Freedman.BPar s)
          (runRad 4096 (GapBIn.schedRad z.H Freedman.BPar) s.val) := by
  have h0 := Real.rpow_nonneg (z.H.clock_pos (s.val + 1)).le (-10 : ℝ)
  have h1 : 0 ≤ (GapBIn.schedRad z.H Freedman.BPar s).r1 := h0
  unfold midRad
  exact (le_add_of_nonneg_right h1).trans (le_add_of_nonneg_left h0)

/-- **Replay cuts and numerical failure events** of the stored run. -/
def dag3 (L : LocalRow z T) {N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ}
    {n : ReplayNode z.H.L z.P.Nc z.H.m → ℕ} (G : DagRow z T N n) {bad : z.Om → Finset ℝ}
    (hbad : ∀ ω, z.S0.initCuts ⊆ bad ω) (hE : ExSoundRow z T bad) (hF : TrialRow z T bad) :
    SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS where
  dagCuts := N
  dagBound := n
  hdagBound_pos := G.pos
  hdagBound_ord := G.ord
  hdagBound_heat := G.heat
  hdag_step := G.step
  ordNumFail := ordFail (RL3 z T)
  ordNumFail_supp := ordFail_supp_contract
    (GapBIn.runGeom_sched (privFam z.I) _ _ _ L.ok z.S0 (z.facts.sched 0) L.near1 L.near2)
    (schedRunLocOK _ _ _ _ L.ok z.S0) fun s =>
      (midRad_le z s).trans (GapBIn.hrad_sched z.H Freedman.BPar (z.facts.extra 0).2.2.2 s)
  ordNumFail_cyl := ordFail_cyl_contract (bad := bad) (schedRunLocOK _ _ _ _ L.ok z.S0) (fun _ _ => rfl)
    (fun ω E hE hn => (sched_start0 (privFam z.I) (aPass3 k.Cin) k.B0 k.C₅ T z.S0 ω).1 E hE
      fun h => hn (hbad ω h)) hE hF G.tile

variable (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T) (h3 : FirstNearRow z T)
  (h4 : JoinRow z T) (h5 : SecondNearRow z T)
  (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS)

/-- **The two-level sweep** of the horizon. -/
abbrev sweep3 := storedB2 (schedRunLocOK _ _ _ _ L.ok z.S0) (stageMap3 L h1 h2 h3 h4) k.C₁_pos z.facts.sharp
  (fun _ hc _ _ _ h => pin_noclear hc h) (fun _ _ => 1) G

/-- **The commit family** of the horizon. -/
abbrev commitF3 := GapCCore.commitRun exp3_le k.hCθ.le (k.core z.σ z.hσ0 z.hσ_lt) z.coreNum
  (le_trans (by norm_num) k.h5 : (0 : ℝ) ≤ k.C₅) (schedRunLocOK _ _ _ _ L.ok z.S0) k.B0 h5

/-- **The core** of the horizon: sweep and commit of the stored run, from the canonical datum. -/
def core3 : StageCoreB3 z.P z.H z.S0 :=
  coreOfConcrete ha hab hb k.q k.hq_lo k.hq_lt1 4096 (by norm_num) k.σ_exec z.σ z.hσ0 z.hσ_lt z.H z.ht0
    exp3_pos (by unfold KcB; positivity : 0 ≤ KcB) z.coreNum.num z.coreNum.h4 z.coreNum.rooms
    z.facts.small.core (privSpace z.I) (privSite z.I) k.KS _ _ (sweep3 L h1 h2 h3 h4 G)
    (fun ω => ExtraQ.zero z.Ic k.π z.ht0 ω ⟨sched_start0 _ _ _ _ T z.S0 ω, pin_zero ω _⟩)
    (commitF3 L h5)
    (GapCCore.extraQ_commitRun (Qf := Pin3 z T) _ _ _ _ _ _ _ _ (fun _ => rfl)
      (pin_commit _ _ _ _ _ _ _ _ fun _ => rfl))

end Objects

/-! ## 4. Heat, installation rule and provenance -/

section Late

variable {z : Hz k} {T : StoredData z.I} (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T)
  (h3 : FirstNearRow z T) (h4 : JoinRow z T) (h5 : SecondNearRow z T)
  (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS)

/-- The replay of the states after the first reset. -/
theorem replay3 : PostSweepReplay z.P z.H (PrivIx z.I) (PrivV z.I) (privSite z.I)
    (corePre (core3 L h1 h2 h3 h4 h5 G)) (GapCCore.runNode (RL3 z T)) :=
  postSweepReplay_sched _ _ _ _ L.ok (z.facts.extra 0).2.2.2 L.near1 L.near2

variable (hmid : ∀ ω s x, midCuts (RL3 z T) ω s x ⊆ G.dagCuts ω (.prelimReset s x))

include hmid in
/-- The node cuts are cuts of the replay graph. -/
theorem node3 (ω : z.Om) (s : Fin z.H.m) (_ : s.val + 1 ≤ z.H.J_clear) (y : Torus3D z.H.L) :
    GapCCore.runNode (RL3 z T) ω s y ⊆ swNode (core3 L h1 h2 h3 h4 h5 G).sw ω s y :=
  runNode_sub_swNode (core3 L h1 h2 h3 h4 h5 G).sw (hmid ω s) y

/-- **The heat trial inputs over the assembled sweep**, with the constant `k.B0`. -/
def heat3 : GapB.HeatTrialInputs z.P z.H (PrivIx z.I) (PrivV z.I) (privSpace z.I) (privSite z.I)
    (core3 L h1 h2 h3 h4 h5 G).sw (GapB.heatConstsOf z.P k.B0) :=
  coreHeatInputs (core3 L h1 h2 h3 h4 h5 G) (replay3 L h1 h2 h3 h4 h5 G) (node3 L h1 h2 h3 h4 h5 G hmid)
    z.facts.heatRun

/-- The heat contract. -/
abbrev ht3 := coreHeatContract (core3 L h1 h2 h3 h4 h5 G) (replay3 L h1 h2 h3 h4 h5 G)
  (node3 L h1 h2 h3 h4 h5 G hmid) z.facts.heatRun (le_refl k.KS.C_heat_cut)

/-- **The installation rule** on the run. -/
def rule3 : GapC.RunClearingRule ((core3 L h1 h2 h3 h4 h5 G).R (ht3 L h1 h2 h3 h4 h5 G hmid)) :=
  coreClearingRule (core3 L h1 h2 h3 h4 h5 G) (replay3 L h1 h2 h3 h4 h5 G)
    (node3 L h1 h2 h3 h4 h5 G hmid) z.facts.heatRun (le_refl k.KS.C_heat_cut) k.h5 k.hBR
    (by
      have h := k.hχ
      have : (Freedman.BPar : ℝ) + 1 ≥ 2 := by unfold Freedman.BPar; norm_num
      change 10 ≤ k.KS.C_chi
      linarith)
    (fun _ _ _ _ => Finset.subset_union_left) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl

/-- **Provenance** on the run, from soundness and the charge of the numerical failures. -/
def prov3 (hord : ∀ s y, ordFail (RL3 z T) s y ⊆ G.ordNumFail s y) :
    StageProvenance3 z.P z.H z.S0 (core3 L h1 h2 h3 h4 h5 G) (ht3 L h1 h2 h3 h4 h5 G hmid)
      (60 * (Freedman.BPar : ℝ)) (GapC.Geo.swCord Freedman.BPar 4096) (GapC.Geo.swSep k.q) :=
  (core3 L h1 h2 h3 h4 h5 G).provenance_of_schedule (ht3 L h1 h2 h3 h4 h5 G hmid) (privFam z.I)
    (aPass3 k.Cin) stageSign
    (fun ω s _ E => sweepDec ((RL3 z T).sweep s) z.P.u z.P.v ω (runPair (RL3 z T) z.P.u z.P.v ω s.val) E)
    (fun ω s E => storedB2_sweepState (schedRunLocOK _ _ _ _ L.ok z.S0) (stageMap3 L h1 h2 h3 h4) k.C₁_pos
      z.facts.sharp (fun _ hc _ _ _ h => pin_noclear hc h) (fun _ _ => 1) G ω s _ _ _ _ E)
    (runSound_stored (schedRunLocOK _ _ _ _ L.ok z.S0) (stageMap3 L h1 h2 h3 h4) k.C₁_pos z.facts.sharp
      (fun _ hc _ _ _ h => pin_noclear hc h) (fun _ _ => 1) G (core3 L h1 h2 h3 h4 h5 G).CM z.S0
      (core3 L h1 h2 h3 h4 h5 G).hbuf0 (ht3 L h1 h2 h3 h4 h5 G hmid) h1)
    (runNumFailCharged_stored (schedRunLocOK _ _ _ _ L.ok z.S0) (stageMap3 L h1 h2 h3 h4) k.C₁_pos z.facts.sharp
      (fun _ hc _ _ _ h => pin_noclear hc h) (fun _ _ => 1) G (core3 L h1 h2 h3 h4 h5 G).CM z.S0
      (core3 L h1 h2 h3 h4 h5 G).hbuf0 (ht3 L h1 h2 h3 h4 h5 G hmid) hord) le_rfl k.hχ z.facts.birth k.hu
    z.facts.sweepClock (fun s => z.facts.sched s.val) (rule3 L h1 h2 h3 h4 h5 G hmid)

end Late

/-! ## 5. Soundness on the exact run

`ExSound` is not an input: it follows from `SoundRow` for the run built from the same stored data.  The
numerical failure events do not enter the states of the run, so the run is first built with empty
failure events; its final cuts are the exceptional energies. -/

section Exact

variable {z : Hz k} {T : StoredData z.I} (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T)
  (h3 : FirstNearRow z T) (h4 : JoinRow z T) (h5 : SecondNearRow z T)
  {N : z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ} {n : ReplayNode z.H.L z.P.Nc z.H.m → ℕ}
  (G : DagRow z T N n)

/-- The replay cuts with empty numerical failure events. -/
def dag0 : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS where
  dagCuts := N
  dagBound := n
  hdagBound_pos := G.pos
  hdagBound_ord := G.ord
  hdagBound_heat := G.heat
  hdag_step := G.step
  ordNumFail := fun _ _ => ∅
  ordNumFail_supp := fun _ _ _ _ _ => by simp
  ordNumFail_cyl := fun s y => by
    classical
    refine ⟨Σ ω : z.Om, Fin (Replay.cellCount (((stageReplayDAG z.H.L z.P.Nc z.H.m
      (replayStepRadius z.P z.H)).preds (.prelimReset s y)).biUnion (N ω))), inferInstance, Finset.univ,
      fun a => {a.1}, fun _ => ∅, fun ω => ?_, fun a _ => ?_, by simp⟩
    · have : (Finset.univ.filter fun a : Σ ω : z.Om, Fin (Replay.cellCount (((stageReplayDAG z.H.L
          z.P.Nc z.H.m (replayStepRadius z.P z.H)).preds (.prelimReset s y)).biUnion (N ω))) =>
          ω ∈ ({a.1} : Finset z.Om)) = Finset.univ.map ⟨fun i => ⟨ω, i⟩, fun i j h => by simpa using h⟩ := by
        ext ⟨ω', i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_map]
        constructor
        · rintro rfl; exact ⟨i, rfl⟩
        · rintro ⟨j, hj⟩; exact (Sigma.mk.inj_iff.1 hj).1
      rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    · have h0 : (fullProductSpace z.H.L z.P.q z.P.hq0 z.P.hq_lt1 z.H.m (PrivIx z.I) (PrivV z.I)
          (privSpace z.I)).eventProb ∅ = 0 := by simp [Replay.FiniteProductSpace.eventProb]
      rw [h0]
      exact mul_nonneg (Real.exp_pos _).le (Replay.FiniteProductSpace.eventProb_nonneg _ _)

/-- **The exceptional energies**: the final cuts of the run. -/
def bad3 (ω : z.Om) : Finset ℝ :=
  GapC.repairedFinalCuts z.P z.H z.S0 ((core3 L h1 h2 h3 h4 h5 (dag0 G)).inputs
    (ht3 L h1 h2 h3 h4 h5 (dag0 G) G.mid)) ω

theorem init_sub_bad3 (ω : z.Om) : z.S0.initCuts ⊆ bad3 L h1 h2 h3 h4 h5 G ω :=
  GapC.run_cuts_mono (S0 := z.S0) (I := (core3 L h1 h2 h3 h4 h5 (dag0 G)).inputs
    (ht3 L h1 h2 h3 h4 h5 (dag0 G) G.mid)) ω 0 (Nat.zero_le _) z.H.m (Nat.zero_le _) le_rfl

/-- **`ExSound`** off the final cuts of the run. -/
theorem exSound3 : ExSound (RL3 z T) (rst1 z) (rst2 z) (initStageState z.P z.H z.S0)
    (bad3 L h1 h2 h3 h4 h5 G) :=
  storedRun_exSound (schedRunLocOK _ _ _ _ L.ok z.S0) (stageMap3 L h1 h2 h3 h4) k.C₁_pos z.facts.sharp
      (fun _ hc _ _ _ h => pin_noclear hc h) (fun _ _ => 1) (dag0 G) exp3_le k.hCθ.le (k.core z.σ z.hσ0 z.hσ_lt)
      z.coreNum (le_trans (by norm_num) k.h5 : (0 : ℝ) ≤ k.C₅) k.B0 h5
      (core3 L h1 h2 h3 h4 h5 (dag0 G)).commit_buf
      z.S0 (core3 L h1 h2 h3 h4 h5 (dag0 G)).hbuf0 (ht3 L h1 h2 h3 h4 h5 (dag0 G) G.mid) (fun _ => rfl) h1

/-- The replay data of the run, with its numerical failure events. -/
def dagF {bad : z.Om → Finset ℝ} (hF : TrialRow z T bad) :
    SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS :=
  dag3 L G (bad := fun ω => bad3 L h1 h2 h3 h4 h5 G ω ∪ bad ω)
    (fun ω => (init_sub_bad3 L h1 h2 h3 h4 h5 G ω).trans Finset.subset_union_left)
    (fun ω s E hE hn => exSound3 L h1 h2 h3 h4 h5 G ω s E hE fun h => hn (Finset.mem_union_left _ h))
    (fun ω s E hE hn => hF ω s E hE fun h => hn (Finset.mem_union_right _ h))

end Exact

/-! ## 6. The target theorem -/

section Target

variable (k)
  (T : ∀ z : Hz k, StoredData z.I)
  (N : ∀ z : Hz k, z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ)
  (n : ∀ z : Hz k, ReplayNode z.H.L z.P.Nc z.H.m → ℕ)
  (bad : ∀ z : Hz k, z.Om → Finset ℝ)
  (hLocal : ∀ z, LocalRow z (T z)) (hSound : ∀ z, SoundRow z (T z)) (hRetry : ∀ z, RetryRow z (T z))
  (hFirst : ∀ z, FirstNearRow z (T z)) (hJoin : ∀ z, JoinRow z (T z))
  (hSecond : ∀ z, SecondNearRow z (T z)) (hDag : ∀ z, DagRow z (T z) (N z) (n z))
  (hTrial : ∀ z, TrialRow z (T z) (bad z))

/-- **`AssemblyCoreInputs3`** for the stored run. -/
def coreInputs3 : AssemblyCoreInputs3 a b ha hab hb where
  q := k.q
  hq_lo := k.hq_lo
  hq_lt1 := k.hq_lt1
  Nc := 4096
  hNc := by norm_num
  B0 := k.B0
  σ_exec := k.σ_exec
  hσ_exec_pos := k.hσ_pos
  hσ_heat := k.hσ_heat
  C_ord_cut := k.KS.C_ord_cut
  C_heat_cut := k.KS.C_heat_cut
  c_fail := k.KS.c_fail
  γ_fail := k.KS.γ_fail
  C_chi := k.KS.C_chi
  C_u := k.KS.C_u
  hCord_nn := k.KS.hCord_nn
  hCheat_nn := k.KS.hCheat_nn
  hcfail_pos := k.KS.hc_pos
  hγfail_pos := k.KS.hγ_pos
  hcfail_le_one := k.hc1
  hγfail_le_heat := k.hγ
  hCchi_ge1 := k.KS.hCchi_ge1
  hCu_ge1 := k.KS.hCu_ge1
  core := fun σ hσ0 hσ_lt H ht0 =>
    let z : Hz k := ⟨σ, hσ0, hσ_lt, H, ht0⟩
    core3 (hLocal z) (hSound z) (hRetry z) (hFirst z) (hJoin z) (hSecond z)
      (dagF (hLocal z) (hSound z) (hRetry z) (hFirst z) (hJoin z) (hSecond z) (hDag z) (hTrial z))
  core_consts := fun _ _ _ _ _ => ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  heat := fun σ hσ0 hσ_lt H ht0 =>
    let z : Hz k := ⟨σ, hσ0, hσ_lt, H, ht0⟩
    heat3 (hLocal z) (hSound z) (hRetry z) (hFirst z) (hJoin z) (hSecond z) _ (hDag z).mid

/-- **`AssemblyProvenance3`** for the stored run. -/
def provenance3 : AssemblyProvenance3
    (coreInputs3 k T N n bad hLocal hSound hRetry hFirst hJoin hSecond hDag hTrial) where
  C_g := 60 * (Freedman.BPar : ℝ)
  C_ord := GapC.Geo.swCord Freedman.BPar 4096
  c_o := GapC.Geo.swSep k.q
  hCg_nn := by positivity
  hCord_ge1 := by
    unfold GapC.Geo.swCord Freedman.BPar
    norm_num
  hco_pos := GapC.Geo.swSep_pos (by linarith [k.hq_lo])
  hσ_geo := k.hσ_geo
  prov := fun σ hσ0 hσ_lt H ht0 =>
    let z : Hz k := ⟨σ, hσ0, hσ_lt, H, ht0⟩
    prov3 (hLocal z) (hSound z) (hRetry z) (hFirst z) (hJoin z) (hSecond z) _ (hDag z).mid
      fun _ _ => Finset.Subset.refl _

include T N n bad hLocal hSound hRetry hFirst hJoin hSecond hDag hTrial in
/-- **Pure AC from the inputs of the parts.** Every hypothesis is about the one stored run of the horizon. -/
theorem anderson3d_pure_AC_skeleton :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ σ : ℝ, 0 < σ → σ < σ₀ →
        ∃ u v : ℝ, -6 < u ∧ u < a ∧ b < v ∧ v < 6 ∧
          ∀ᵐ ω ∂bernoulliMeasure3D,
            (∀ x : Site3D, (spectralMeasure σ ω x).singularPart volume (Set.Ioo u v) = 0) ∧
            (∀ c d : ℝ, u ≤ c → c < d → d ≤ v →
              ∃ x : Site3D, 0 < spectralMeasure σ ω x (Set.Ioo c d)) :=
  anderson3d_pure_AC_buffered3_provenance ha hab hb _
    (provenance3 k T N n bad hLocal hSound hRetry hFirst hJoin hSecond hDag hTrial)

end Target

end

end Anderson3D.FullAssemblyRepaired3

