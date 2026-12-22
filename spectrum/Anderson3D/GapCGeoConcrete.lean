import Anderson3D.GapCGeoCommit

/-!
# Part C geometry: one concrete constructor with `q`-only constants

`RunGeometryContract.ofConcrete` builds the run-tied geometry contract through
`RunGeometryContract.ofLeafProvenance`. Its inputs (`RunGeoInputs`) are provenance facts about the
run `repairedRun P H S0 I`; no numerics, no abstract radii and no covering remain:

* `commit`, `rule`: the commit data on the run and the installation rule;
* `guard` (P1), `install` (T1), `ordGroups`: the ordinary sweep (Part A);
* `heat_late`: no heat failure is recorded after the clearing cutoff (proved for Part B's
  `heatContract` in `GapCGeoWire.lean`).

The post-cutoff abort event and its covering are proved here: the abort is the union of the
ordinary numerical failure and the late alarm, and `ordNumFail_cyl` is its covering.

The only smallness condition is `H.clock 0 ≤ geoClockThresh P.q C_g C_ord c_o 2 (1/2)`, and the
constants are listed in `ofConcrete_consts`. `exists_uniform_geometry` states the uniformity: constants
and a `σ`-threshold are chosen from `q, C_g, C_ord, c_o` before the horizon and before `σ`.
-/

namespace Anderson3D.GapC

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.Multiscale AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {S0 : Stage0StartData P H}
  {I : RepairedStageReplayInputs P H}

/-! ## 1. The post-cutoff abort event and its covering -/

/-- Post-cutoff abort: ordinary numerical failure, or the late spatial count alarm. -/
def geoAbort (P : ScaleParams) (H : HorizonConfig P) (I : RepairedStageReplayInputs P H)
    (s : Fin H.m) (y : Torus3D H.L) : Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal) :=
  I.sw.ordNumFail s y ∪
    (if (H.clock (s.val + 1)) ^ Freedman.aPar < H.lam then
      liftFlipEvent (spatialCountAlarmFlipEvent H.L H.m (s.val + 1)
        (Nat.ceil (I.sw.C_chi * (H.clock (s.val + 1)) ^ (-Freedman.chiPar))) y)
    else ∅)

/-- Past the cutoff every birth leaf is in `geoAbort`. -/
theorem birthLeaf_mem_geoAbort
    (hheat : ∀ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val → I.ht.heatNumFail s y = ∅)
    (s : Fin H.m) (y : Torus3D H.L) (ω : FullOmega H.L H.m I.PrivCoord I.PrivVal)
    (hs : H.J_clear ≤ s.val) (hleaf : birthLeaf P H I s y ω) : ω ∈ geoAbort P H I s y := by
  unfold geoAbort
  rcases hleaf with h | h | ⟨hlam, h⟩
  · exact Finset.mem_union_left _ h
  · rw [hheat s y hs] at h
    exact absurd h (Finset.notMem_empty ω)
  · refine Finset.mem_union_right _ ?_
    simp only [hlam, ↓reduceIte]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ ω, h⟩

/-- Covering of `geoAbort`, from `SweepResetExecContract.ordNumFail_cyl`. -/
theorem geoAbort_cover (s : Fin H.m) (y : Torus3D H.L) :
    ∃ (α : Type) (_ : Fintype α) (A_all A_feas : Finset α)
      (C Fail : α → Finset (FullOmega H.L H.m I.PrivCoord I.PrivVal)),
      A_feas ⊆ A_all ∧
      (∀ ω, (A_all.filter fun a => ω ∈ C a).card ≤
        Replay.cellCount (((stageReplayDAG H.L P.Nc H.m (replayStepRadius P H)).preds
          (.prelimReset s y)).biUnion (I.sw.dagCuts ω))) ∧
      (∀ a ∈ A_feas,
        (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv).eventProb
            (Fail a) ≤
          Real.exp (-I.sw.c_tile_fail * (H.clock (s.val + 1)) ^ (-I.sw.γ_tile_fail)) *
            (fullProductSpace H.L P.q P.hq0 P.hq_lt1 H.m I.PrivCoord I.PrivVal I.P_priv).eventProb
              (C a)) ∧
      geoAbort P H I s y ⊆ A_feas.biUnion Fail ∪
        (if (H.clock (s.val + 1)) ^ Freedman.aPar < H.lam then
          liftFlipEvent (spatialCountAlarmFlipEvent H.L H.m (s.val + 1)
            (Nat.ceil (I.sw.C_chi * (H.clock (s.val + 1)) ^ (-Freedman.chiPar))) y)
        else ∅) := by
  obtain ⟨α, hα, A, C, Fail, hcount, hprob, hsub⟩ := I.sw.ordNumFail_cyl s y
  exact ⟨α, hα, A, A, C, Fail, subset_refl _, fun ω => (hcount ω).le, hprob,
    Finset.union_subset_union hsub (subset_refl _)⟩

/-! ## 2. Provenance inputs -/

/-- **Provenance inputs of the concrete geometry constructor**, all about the run
`repairedRun P H S0 I`. -/
structure RunGeoInputs (P : ScaleParams) (H : HorizonConfig P) (S0 : Stage0StartData P H)
    (I : RepairedStageReplayInputs P H) (C_g C_ord c_o : ℝ) where
  /-- Commit data on the run. -/
  commit : RunCommitData P H S0 I
  /-- The installation rule for this commit data. -/
  rule : RunClearingRule commit
  /-- (P1) Birth provenance of the sweep, radii `C_g t^{-u}` and `t^{-(8+ν)}`. The guard form
  `RunSweepGuardProvenance` implies it (`RunSweepGuardProvenance.toBirth`). -/
  guard : RunSweepBirthProvenance P H S0 I (geoGuard H C_g) (geoRf H) (geoRc H)
  /-- (T1) Ordinary installation provenance. -/
  install : RunSweepInstallProvenance P H S0 I
  /-- Ordinary installation groups: sizes `⌈C_ord t^{-3u}⌉`, separations `c_o t^{-6u}`. -/
  ordGroups : RunOrdInstallGroups P H S0 I (ceilM H (3 * Freedman.uPar) C_ord) (ordSep H c_o)
  /-- No heat failure is recorded past the clearing cutoff. -/
  heat_late : ∀ (s : Fin H.m) (y : Torus3D H.L), H.J_clear ≤ s.val → I.ht.heatNumFail s y = ∅

/-- A larger guard constant is allowed. -/
theorem RunSweepGuardProvenance.mono_const {C_g C_g' : ℝ} (hC : C_g ≤ C_g')
    (h : RunSweepGuardProvenance P H S0 I (geoGuard H C_g)) :
    RunSweepGuardProvenance P H S0 I (geoGuard H C_g') := by
  have hle : ∀ j, geoGuard H C_g j ≤ geoGuard H C_g' j := fun j =>
    mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (H.clock_pos j).le _)
  intro ω k hk E y hE hnc hy
  rcases h ω k hk E y hE hnc hy with ⟨y', hy', hd⟩ | ⟨y', hd, hl⟩
  · exact Or.inl ⟨y', hy', hd.trans (hle _)⟩
  · exact Or.inr ⟨y', hd.trans (hle _), hl⟩

/-- A larger guard constant is allowed (birth form). -/
theorem RunSweepBirthProvenance.mono_const {C_g C_g' : ℝ} (hC : C_g ≤ C_g') {gL : ℕ → ℝ}
    {Rc : ℕ → ℕ} (h : RunSweepBirthProvenance P H S0 I (geoGuard H C_g) gL Rc) :
    RunSweepBirthProvenance P H S0 I (geoGuard H C_g') gL Rc := by
  have hle : ∀ j, geoGuard H C_g j ≤ geoGuard H C_g' j := fun j =>
    mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (H.clock_pos j).le _)
  intro ω k hk E y hE hnc hy
  rcases h ω k hk E y hE hnc hy with ⟨y', hy', hd⟩ | ⟨y', hd, hl⟩ | h3
  · exact Or.inl ⟨y', hy', hd.trans (hle _)⟩
  · exact Or.inr (Or.inl ⟨y', hd.trans (hle _), hl⟩)
  · exact Or.inr (Or.inr h3)

/-! ## 3. The constructor -/

/-- The clock threshold of the constructor (clearing groups: `C_clr = 2`, `c_c = 1/2`). -/
def geoThresh (q C_g C_ord c_o : ℝ) : ℝ := geoClockThresh q C_g C_ord c_o 2 (1 / 2)

lemma geoThresh_pos {q C_g C_ord c_o : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hCg : 0 ≤ C_g)
    (hCo : 1 ≤ C_ord) (hco : 0 < c_o) : 0 < geoThresh q C_g C_ord c_o :=
  geoClockThresh_pos hq0 hq1 hCg hCo hco (by norm_num) (by norm_num)

/-- **The run-tied geometry contract from provenance and one clock threshold.** -/
def RunGeometryContract.ofConcrete {C_g C_ord c_o : ℝ} (hCg : 0 ≤ C_g) (hCo : 1 ≤ C_ord)
    (hco : 0 < c_o) (G : RunGeoInputs P H S0 I C_g C_ord c_o)
    (hsmall : H.clock 0 ≤ geoThresh P.q C_g C_ord c_o) : RunGeometryContract P H S0 I :=
  have hK := geoClassK_pos P.hq0 P.hq_lt1
  have hnum : H.clock 0 ≤ geoClockNum P.q C_g := hsmall.trans (min_le_left _ _)
  RunGeometryContract.ofLeafProvenance P H S0 I (g := geoGuard H C_g) (gL := geoRf H)
    (Rf := geoRfc H) (D := geoD H) (R4 := geoR4 H) (Rc := geoRc H) (geoGuard_nonneg H hCg)
    (geoRfc_nonneg H) (geoRfc_mono H) (geoRf_le_geoRfc H) (geoD_nonneg H) G.guard
    G.rule.leafProvenance G.install G.rule.installSpecSmall 1 (geoCguard P.q C_g) (1 + C_g)
    (16 * geoClassK P.q * C_ord) (16 * geoClassK P.q * 2) le_rfl
    (one_le_geoCguard P.hq0 P.hq_lt1 hCg) (by linarith)
    (by have : 0 < C_ord := by linarith
        positivity)
    (by positivity) (fun j _ _ => geoN1 H hCg j) (fun j _ _ => geoN2F H hCg hnum j)
    (fun j _ _ => geoN3 H j) (fun j _ _ => geoN5 H hCg j)
    (geoAbort P H I) (birthLeaf_mem_geoAbort G.heat_late) (fun s y _ => geoAbort_cover s y)
    (earlyTerminalMetric_of_thresh hCo (by norm_num) hco (by norm_num) G.ordGroups
      (G.rule.clrInstallGroups (hnum.trans (geoClockNum_le P.hq0 P.hq_lt1 hCg))) hsmall)

/-- **The constants of `ofConcrete` depend on `q`, `C_g`, `C_ord` only.** -/
theorem RunGeometryContract.ofConcrete_consts {C_g C_ord c_o : ℝ} (hCg : 0 ≤ C_g)
    (hCo : 1 ≤ C_ord) (hco : 0 < c_o) (G : RunGeoInputs P H S0 I C_g C_ord c_o)
    (hsmall : H.clock 0 ≤ geoThresh P.q C_g C_ord c_o) :
    let K := RunGeometryContract.ofConcrete hCg hCo hco G hsmall
    K.C_exp = 1 ∧ K.C_guard = geoCguard P.q C_g ∧ K.C_clr_rad = 1 + C_g ∧
      K.c_ord_cut = 16 * geoClassK P.q * C_ord ∧ K.c_clr_cut = 16 * geoClassK P.q * 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. Uniformity in the horizon and in `σ` -/

/-- The `σ`-threshold of the constructor. -/
def geoSigma (q C_g C_ord c_o : ℝ) : ℝ := Real.sqrt (geoThresh q C_g C_ord c_o) / 2

lemma geoSigma_pos {q C_g C_ord c_o : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hCg : 0 ≤ C_g)
    (hCo : 1 ≤ C_ord) (hco : 0 < c_o) : 0 < geoSigma q C_g C_ord c_o :=
  half_pos (Real.sqrt_pos.mpr (geoThresh_pos hq0 hq1 hCg hCo hco))

/-- `σ ≤ geoSigma` gives the clock condition for every horizon. -/
lemma clock_small_of_geoSigma (H : HorizonConfig P) {C_g C_ord c_o : ℝ} (hCg : 0 ≤ C_g)
    (hCo : 1 ≤ C_ord) (hco : 0 < c_o) (hσ : P.σ ≤ geoSigma P.q C_g C_ord c_o) :
    H.clock 0 ≤ geoThresh P.q C_g C_ord c_o :=
  clock_zero_le_of_sigma H (geoThresh_pos P.hq0 P.hq_lt1 hCg hCo hco).le hσ

/-- **Uniform geometry.** The `σ`-threshold and the five constants are fixed by `q`, `C_g`,
`C_ord`, `c_o`; they serve every parameter bundle with that `q` and small `σ`, every horizon,
every stage-0 datum and all inputs. -/
theorem exists_uniform_geometry {q C_g C_ord c_o : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hCg : 0 ≤ C_g) (hCo : 1 ≤ C_ord) (hco : 0 < c_o) :
    ∃ σ_geo C_exp C_guard C_clr_rad c_ord_cut c_clr_cut : ℝ,
      0 < σ_geo ∧ 1 ≤ C_exp ∧ 1 ≤ C_guard ∧ 1 ≤ C_clr_rad ∧ 0 < c_ord_cut ∧ 0 < c_clr_cut ∧
      ∀ (P : ScaleParams), P.q = q → P.σ ≤ σ_geo →
      ∀ (H : HorizonConfig P) (S0 : Stage0StartData P H) (I : RepairedStageReplayInputs P H),
        RunGeoInputs P H S0 I C_g C_ord c_o →
        ∃ K : RunGeometryContract P H S0 I,
          K.C_exp = C_exp ∧ K.C_guard = C_guard ∧ K.C_clr_rad = C_clr_rad ∧
            K.c_ord_cut = c_ord_cut ∧ K.c_clr_cut = c_clr_cut := by
  have hK := geoClassK_pos hq0 hq1
  have hCo0 : 0 < C_ord := by linarith
  refine ⟨geoSigma q C_g C_ord c_o, 1, geoCguard q C_g, 1 + C_g, 16 * geoClassK q * C_ord,
    16 * geoClassK q * 2, geoSigma_pos hq0 hq1 hCg hCo hco, le_rfl, one_le_geoCguard hq0 hq1 hCg,
    by linarith, by positivity, by positivity, ?_⟩
  rintro P rfl hσ H S0 I G
  have hsmall := clock_small_of_geoSigma H hCg hCo hco hσ
  exact ⟨RunGeometryContract.ofConcrete hCg hCo hco G hsmall, rfl, rfl, rfl, rfl, rfl⟩

end

end Anderson3D.GapC
