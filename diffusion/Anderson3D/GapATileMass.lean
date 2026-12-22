import Anderson3D.GapAExec

/-!
# Part A: mass-aware ordinary sweep (each site at its own clock)

During a sweep a surviving site has clock `t_i ∈ {t, q t}`:
`t` before its slot is processed, `q t` afterwards.  With
`t_i = mass i * t` the true diagonal of an active site is `a_i - mass i * t * r_i`.
`OrdinaryTile.initTileExecState` starts every tile with mass `1` at every active site, so it is the
right entering state for the first tile only.  Here the masses are carried from tile to tile.

* `initTileExecStateM T st0 mass0 initSign`: entering state of a trial with entering masses
  `mass0`; `portMass`, `sqrtA`, `fullG` and the preconversion use the site's own clock, and `fullG`
  is the inverse of the mixed-clock operator (`tilePhysOp_mul_fullG_initM`).
* `runTilePrefixM`, `tileNumFailEventM`, `buildOrdinaryTileOutcomeM`, `tilePostMassM`,
  `prefixTranscriptM`, `tileFiltrationM`: the stopped trial (for the probability bounds).
* `runTileFreeM`: the exact run without numerical stops (`runTileFreeM_eq`: the stopped run through
  the first stop).
* `TileDecision`, `SweepAccM`, `tileStepM`, `sweepRunM`, `prefixAccM`, `sweepEndM`: the exact sweep
  follows GIVEN accept / retry decisions; a committed tile stores its final masses, a rolled-back
  tile keeps the entering ones.
* `…_of_one`: with mass `1` on the active set and `st0.t = t_s` everything is the old definition.
* `SweepScheduleValid`: the geometric validity conditions of a schedule.
-/

namespace Anderson3D.OrdinaryTile

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-! ## 1. Mixed-clock operator and entering state -/

/-- Physical diagonal with site clocks `mass i * t`. -/
def mixedDiag {L : ℕ} [NeZero L] (t : ℝ) (st : GlobalStageState L) (mass : Torus3D L → ℝ)
    (i : Torus3D L) : ℂ :=
  match (st.site i).kind with
  | .terminal => ((st.site i).a : ℂ)
  | _ => ((st.site i).a : ℂ) - ((mass i * t : ℝ) : ℂ) * (st.site i).rExact

/-- Physical operator with site clocks `mass i * t`. -/
def mixedOp {L : ℕ} [NeZero L] (t : ℝ) (st : GlobalStageState L) (mass : Torus3D L → ℝ) :
    Matrix (Torus3D L) (Torus3D L) ℂ :=
  -Operator.torusAdj3D L + Matrix.diagonal (mixedDiag t st mass) - (st.E : ℂ) • 1

/-- Preconversion of the sites of `S`, each at its own clock `mass i * t`. -/
def preconvertStateM {L : ℕ} [NeZero L] (t : ℝ) (st : GlobalStageState L) (mass : Torus3D L → ℝ)
    (S : Finset (Torus3D L)) : GlobalStageState L :=
  { st with site := fun i => if i ∈ S then preconvertSite (mass i * t) (st.site i) else st.site i }

/-- **Entering state of a tile trial with entering masses `mass0`** (`mass0` is only read on the
active set). -/
def initTileExecStateM (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool) : TileExecState P H T :=
  let stConv := preconvertStateM T.t st0 mass0 (T.preconvSet st0)
  let pm : Torus3D H.L → ℝ := fun i => if i ∈ stConv.activeSet then mass0 i else 0
  { initTileExecState T st0 initSign with
    curSt := stConv
    portMass := pm
    sqrtA := fun i => cSqrt (if (stConv.site i).kind = .coupled then
      Replay.A_coupled (stConv.site i).a (pm i * T.t) (stConv.site i).rExact
      else ((stConv.site i).ℓ : ℂ))
    fullG := (mixedOp T.t stConv pm)⁻¹ }

/-- Run `k` steps of the trial from the mass-aware entering state. -/
def runTilePrefixM (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) : TileExecState P H T :=
  Nat.rec (initTileExecStateM T st0 mass0 initSign) (fun _ prev => stepTileExec T A_pass ω prev) k

/-- Numerical failure event of the mass-aware trial (verbatim `tileNumFailEvent`). -/
def tileNumFailEventM (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) : Finset (TileOmega P H T) :=
  let run := runTilePrefixM T st0 mass0 initSign A_pass
  Finset.univ.filter fun ω =>
    (∃ i ∈ T.Q_test, ∃ j ∈ T.Q_test, ∃ k ≤ T.numSlots,
      (1 / 4 : ℝ) * T.t ^ Freedman.sPar ≤ ‖(run k ω).recW i j‖) ∨
    (∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
      (1 / 4 : ℝ) * T.t ^ Freedman.sPar ≤ ‖(run k ω).recU i‖) ∨
    (∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
      (1 / 4 : ℝ) * T.Hscale * T.t ^ (Freedman.kPar / 4) ≤ |(run k ω).recH i|) ∨
    (∃ i ∈ T.Q_test, ∃ k ≤ T.numSlots,
      T.t ^ (T.rExp - P.d_col / 2) ≤ (run k ω).recS i) ∨
    (∃ k ≤ T.numSlots, (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤ ‖(run k ω).recJ‖) ∨
    (∃ k ≤ T.numSlots, (1 / 4 : ℝ) * T.t ^ (Freedman.aStarPar / 2) ≤ ‖(run k ω).recL‖) ∨
    (∃ i ∈ T.K_0, ∃ j ∈ T.K_0, ∃ k ≤ T.numSlots,
      (3 / 8 : ℝ) * A_pass ≤ ‖(run k ω).recPassUnw i j‖ ∨
      (3 / 8 : ℝ) * A_pass ≤ ‖(run k ω).recPassWtd i j‖)

/-- Packaged outcome of the mass-aware trial (verbatim `buildOrdinaryTileOutcome`). -/
def buildOrdinaryTileOutcomeM (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T) :
    StageState.OrdinaryTileOutcome H.L :=
  let stEnd := runTilePrefixM T st0 mass0 initSign A_pass T.numSlots ω
  let nFail := decide (ω ∈ tileNumFailEventM T st0 mass0 initSign A_pass)
  let fail := stEnd.spatialAlarm || nFail
  { failed := fail
    spatialAlarm := stEnd.spatialAlarm
    numFail := nFail
    postSite := if fail then st0.site else stEnd.curSt.site
    hardPendingAdded := if fail then T.Q_test ∩ st0.activeSet else ∅
    newTerminals := if fail then ∅ else st0.activeSet \ stEnd.curSt.activeSet
    provisionalGuards := if fail then ∅ else T.preconvSet st0 }

/-- Masses at the end of the trial (to be used only when the trial is committed). -/
def tilePostMassM (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T) : Torus3D H.L → ℝ :=
  (runTilePrefixM T st0 mass0 initSign A_pass T.numSlots ω).portMass

/-- Query transcript of the mass-aware trial. -/
def prefixTranscriptM (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) :
    Fin (k + 1) → (c : TileCoord H.L T.numSlots T.U_phys (H.m - s)) →
      Option (TileVal H.L T.numSlots T.U_phys (H.m - s) c) :=
  fun j c =>
    if c ∈ (runTilePrefixM T st0 mass0 initSign A_pass j.val ω).readCoords then some (ω c) else none

/-- Step filtration of the mass-aware trial. -/
abbrev tileFiltrationM (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) : MeasurableSpace (TileOmega P H T) :=
  MeasurableSpace.comap (prefixTranscriptM T st0 mass0 initSign A_pass k) ⊤

/-! ### The entering state is consistent -/

lemma preconvertStateM_kind_terminal {L : ℕ} [NeZero L] (t : ℝ) (st : GlobalStageState L)
    (mass : Torus3D L → ℝ) (S : Finset (Torus3D L)) (i : Torus3D L) :
    ((preconvertStateM t st mass S).site i).kind = .terminal ↔ (st.site i).kind = .terminal := by
  change (if i ∈ S then preconvertSite (mass i * t) (st.site i) else st.site i).kind = _ ↔ _
  split_ifs
  · exact GapA.Exec.preconvertSite_kind_terminal_iff _ _
  · exact Iff.rfl

lemma preconvertStateM_activeSet {L : ℕ} [NeZero L] (t : ℝ) (st : GlobalStageState L)
    (mass : Torus3D L → ℝ) (S : Finset (Torus3D L)) :
    (preconvertStateM t st mass S).activeSet = st.activeSet := by
  ext i
  simp only [GlobalStageState.activeSet, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
    preconvertStateM_kind_terminal]

/-- The preconversion at the site's own clock keeps the physical diagonal exactly. -/
theorem preconvertStateM_mixedDiag {L : ℕ} [NeZero L] (t : ℝ) (st : GlobalStageState L)
    (mass : Torus3D L → ℝ) (S : Finset (Torus3D L)) (hne : ∀ i ∈ S, mass i * t ≠ 0) :
    mixedDiag t (preconvertStateM t st mass S) mass = mixedDiag t st mass := by
  funext i
  unfold mixedDiag preconvertStateM
  dsimp only
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    unfold preconvertSite
    cases hk : (st.site i).kind with
    | coupled =>
      have htc : ((mass i * t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne i hi)
      simp only [↓reduceIte]
      rw [mul_div_cancel₀ _ htc]; ring
    | auxiliary => simp [hk]
    | terminal => simp [hk]
  · simp only [hi, ↓reduceIte]

/-- Entering masses. -/
lemma initM_portMass (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ)
    (initSign : Torus3D H.L → Bool) (i : Torus3D H.L) :
    (initTileExecStateM T st0 mass0 initSign).portMass i = if i ∈ st0.activeSet then mass0 i else 0 := by
  change (if i ∈ (preconvertStateM T.t st0 mass0 (T.preconvSet st0)).activeSet then mass0 i else 0) = _
  rw [preconvertStateM_activeSet]

lemma tilePhysDiag_eq_mixedDiag (T : TileConfig P H s l) (st : TileExecState P H T) :
    tilePhysDiag T st = mixedDiag T.t st.curSt st.portMass := rfl

lemma tilePhysOp_eq_mixedOp (T : TileConfig P H s l) (st : TileExecState P H T) :
    tilePhysOp T st = mixedOp T.t st.curSt st.portMass := rfl

/-- The entering `sqrtA` is the square root of the entering `tileSiteA`. -/
lemma initM_sqrtA (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ)
    (initSign : Torus3D H.L → Bool) (i : Torus3D H.L) :
    (initTileExecStateM T st0 mass0 initSign).sqrtA i =
      cSqrt (tileSiteA T (initTileExecStateM T st0 mass0 initSign) i) := rfl

/-- `mixedOp` only reads the masses of active sites. -/
lemma mixedOp_congr {L : ℕ} [NeZero L] (t : ℝ) (st : GlobalStageState L) (m m' : Torus3D L → ℝ)
    (h : ∀ i ∈ st.activeSet, m i = m' i) : mixedOp t st m = mixedOp t st m' := by
  have hd : mixedDiag t st m = mixedDiag t st m' := by
    funext i
    unfold mixedDiag
    cases hk : (st.site i).kind with
    | terminal => rfl
    | coupled => rw [h i (by simp [GlobalStageState.activeSet, hk])]
    | auxiliary => rw [h i (by simp [GlobalStageState.activeSet, hk])]
  unfold mixedOp; rw [hd]

lemma preconvSet_subset_active (T : TileConfig P H s l) (st0 : GlobalStageState H.L) :
    T.preconvSet st0 ⊆ st0.activeSet := by
  intro i hi
  unfold TileConfig.preconvSet at hi
  split_ifs at hi
  · exact (Finset.mem_inter.mp hi).2
  · rcases Finset.mem_union.mp (Finset.mem_inter.mp hi).2 with h | h
    · exact st0.pendingSet_subset_activeSet h
    · exact (Finset.mem_filter.mp h).1

/-- **The entering operator is the mixed-clock operator of the state before the preconversion.** -/
theorem tilePhysOp_initM (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool)
    (hne : ∀ i ∈ T.preconvSet st0, mass0 i ≠ 0) :
    tilePhysOp T (initTileExecStateM T st0 mass0 initSign) = mixedOp T.t st0 mass0 := by
  rw [tilePhysOp_eq_mixedOp]
  change mixedOp T.t (preconvertStateM T.t st0 mass0 (T.preconvSet st0)) _ = _
  rw [mixedOp_congr T.t _ _ mass0 (fun i hi => ?_)]
  · unfold mixedOp
    rw [preconvertStateM_mixedDiag T.t st0 mass0 _ (fun i hi => mul_ne_zero (hne i hi) T.t_pos.ne')]
    rfl
  · rw [initM_portMass, ite_eq_left (by rwa [preconvertStateM_activeSet] at hi)]

/-- **`fullG` is the inverse of the entering operator** (`TilePrestateCond.hHG` at step `0`). -/
theorem tilePhysOp_mul_fullG_initM (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool)
    (hne : ∀ i ∈ T.preconvSet st0, mass0 i ≠ 0) (hdet : IsUnit (mixedOp T.t st0 mass0).det) :
    tilePhysOp T (initTileExecStateM T st0 mass0 initSign) *
      (initTileExecStateM T st0 mass0 initSign).fullG = 1 := by
  change _ * (tilePhysOp T (initTileExecStateM T st0 mass0 initSign))⁻¹ = 1
  rw [tilePhysOp_initM T st0 mass0 initSign hne]
  exact Matrix.mul_nonsing_inv _ hdet

/-! ### Mass one: the old definitions -/

/-- At mass `m0` constant on the active set, `mixedOp` is `fullOp` at the clock `m0 * t`. -/
lemma mixedOp_eq_fullOp {L : ℕ} [NeZero L] (t m0 : ℝ) (st st' : GlobalStageState L)
    (mass : Torus3D L → ℝ) (hsite : st'.site = st.site) (hE : st'.E = st.E) (ht : st'.t = m0 * t)
    (h : ∀ i ∈ st.activeSet, mass i = m0) : mixedOp t st mass = st'.fullOp := by
  have hd : mixedDiag t st mass = st'.physDiag := by
    funext i
    unfold mixedDiag GlobalStageState.physDiag
    rw [hsite, ht]
    cases hk : (st.site i).kind with
    | terminal => rfl
    | coupled => rw [h i (by simp [GlobalStageState.activeSet, hk])]
    | auxiliary => rw [h i (by simp [GlobalStageState.activeSet, hk])]
  unfold mixedOp GlobalStageState.fullOp
  rw [hd, hE]

theorem initTileExecStateM_of_one (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool) (ht : st0.t = T.t)
    (h1 : ∀ i ∈ st0.activeSet, mass0 i = 1) :
    initTileExecStateM T st0 mass0 initSign = initTileExecState T st0 initSign := by
  have hst : preconvertStateM T.t st0 mass0 (T.preconvSet st0) = preconvertState st0 (T.preconvSet st0) := by
    unfold preconvertStateM preconvertState
    congr 1; funext i
    split_ifs with hi
    · rw [h1 i (preconvSet_subset_active T st0 hi), one_mul, ht]
    · rfl
  have hact : (preconvertState st0 (T.preconvSet st0)).activeSet = st0.activeSet :=
    preconvertState_activeSet st0 _
  have hpm : (fun i => if i ∈ (preconvertState st0 (T.preconvSet st0)).activeSet then mass0 i else 0) =
      fun i => if i ∈ (preconvertState st0 (T.preconvSet st0)).activeSet then (1 : ℝ) else 0 := by
    funext i; split_ifs with hi
    · exact h1 i (hact ▸ hi)
    · rfl
  have hG : (mixedOp T.t (preconvertState st0 (T.preconvSet st0)) (fun i =>
      if i ∈ (preconvertState st0 (T.preconvSet st0)).activeSet then (1 : ℝ) else 0))⁻¹ =
      (preconvertState st0 (T.preconvSet st0)).fullRes := by
    unfold GlobalStageState.fullRes
    rw [mixedOp_eq_fullOp T.t 1 _ (preconvertState st0 (T.preconvSet st0)) _ rfl rfl
      (by rw [one_mul]; exact ht) (fun i hi => by simp only [hi, ↓reduceIte])]
  have hsq : (fun i => cSqrt (if ((preconvertState st0 (T.preconvSet st0)).site i).kind = .coupled then
      Replay.A_coupled ((preconvertState st0 (T.preconvSet st0)).site i).a
        ((if i ∈ (preconvertState st0 (T.preconvSet st0)).activeSet then mass0 i else 0) * T.t)
        ((preconvertState st0 (T.preconvSet st0)).site i).rExact
      else (((preconvertState st0 (T.preconvSet st0)).site i).ℓ : ℂ))) =
      fun i => cSqrt ((preconvertState st0 (T.preconvSet st0)).siteA i) := by
    funext i
    unfold GlobalStageState.siteA
    split_ifs with hk hi
    · rw [h1 i (hact ▸ hi), one_mul, ← ht]; rfl
    · exact absurd (by simp [GlobalStageState.activeSet, hk]) hi
    · rfl
  unfold initTileExecStateM
  dsimp only
  rw [hst, hsq, hpm, hG]
  rfl

theorem runTilePrefixM_of_one (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (ht : st0.t = T.t)
    (h1 : ∀ i ∈ st0.activeSet, mass0 i = 1) :
    runTilePrefixM T st0 mass0 initSign A_pass = runTilePrefix T st0 initSign A_pass := by
  funext k ω
  unfold runTilePrefixM runTilePrefix
  rw [initTileExecStateM_of_one T st0 mass0 initSign ht h1]

theorem tileNumFailEventM_of_one (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (ht : st0.t = T.t)
    (h1 : ∀ i ∈ st0.activeSet, mass0 i = 1) :
    tileNumFailEventM T st0 mass0 initSign A_pass = tileNumFailEvent T st0 initSign A_pass := by
  unfold tileNumFailEventM tileNumFailEvent
  rw [runTilePrefixM_of_one T st0 mass0 initSign A_pass ht h1]

theorem buildOrdinaryTileOutcomeM_of_one (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T)
    (ht : st0.t = T.t) (h1 : ∀ i ∈ st0.activeSet, mass0 i = 1) :
    buildOrdinaryTileOutcomeM T st0 mass0 initSign A_pass ω =
      buildOrdinaryTileOutcome T st0 initSign A_pass ω := by
  unfold buildOrdinaryTileOutcomeM buildOrdinaryTileOutcome
  rw [runTilePrefixM_of_one T st0 mass0 initSign A_pass ht h1,
    tileNumFailEventM_of_one T st0 mass0 initSign A_pass ht h1]

/-! ### The exact run without numerical stops

The accept/reject tests are made on stored local data at the representative energy of a cell;
the exact state at every energy of the cell follows the same
discrete choices, although it may exceed the inner thresholds.  So the exact state uses the run
that ignores the numerical stops.  Spatial aborts depend only on signs and are kept. -/

/-- Forget a numerical stop (a spatial alarm still stops the run). -/
def clearStop {T : TileConfig P H s l} (st : TileExecState P H T) : TileExecState P H T :=
  { st with stopped := st.spatialAlarm }

lemma clearStop_eq {T : TileConfig P H s l} (st : TileExecState P H T)
    (h : st.stopped = st.spatialAlarm) : clearStop st = st := by
  cases st; dsimp only at h; subst h; rfl

/-- **Exact run without numerical stops.** -/
def runTileFreeM (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) : TileExecState P H T :=
  Nat.rec (initTileExecStateM T st0 mass0 initSign)
    (fun _ prev => clearStop (stepTileExec T A_pass ω prev)) k

/-- A raised spatial alarm stops the trial. -/
theorem alarm_stopped_step (T : TileConfig P H s l) (A_pass : ℝ) (ω : TileOmega P H T)
    (st : TileExecState P H T) (h : st.spatialAlarm = true → st.stopped = true) :
    (stepTileExec T A_pass ω st).spatialAlarm = true → (stepTileExec T A_pass ω st).stopped = true := by
  have hadv : ∀ (pre : TileExecState P H T) V f, (advanceTileRecords T A_pass st pre V f).spatialAlarm = true →
      (advanceTileRecords T A_pass st pre V f).stopped = true := by
    intro pre V f ha
    rw [advanceTileRecords_spatialAlarm] at ha
    unfold advanceTileRecords checkStopThresholds
    simp only [ha, Bool.true_or]
  unfold stepTileExec
  by_cases hk : st.stepIdx < T.numSlots
  · simp only [hk, ↓reduceDIte]
    cases hstop : st.stopped
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : st.spatialAlarm ≠ true := fun h' => by rw [h h'] at hstop; exact Bool.noConfusion hstop
      split_ifs
      all_goals first
        | exact hadv _ _ _
        | exact fun _ => rfl
        | exact fun h' => absurd h' h0
    · simp only [↓reduceIte]; exact fun _ => trivial
  · simp only [hk, ↓reduceDIte]; exact h

theorem alarm_stopped_M (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T) (k : ℕ) :
    (runTilePrefixM T st0 mass0 σ₀ A_pass k ω).spatialAlarm = true →
      (runTilePrefixM T st0 mass0 σ₀ A_pass k ω).stopped = true := by
  induction k with
  | zero => intro h; exact Bool.noConfusion h
  | succ k ih => exact alarm_stopped_step T A_pass ω _ ih

/-- **Through the first stop, the free run is the stopped run.** -/
theorem runTileFreeM_eq (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (ω : TileOmega P H T) (k : ℕ)
    (hns : ∀ j < k, (runTilePrefixM T st0 mass0 σ₀ A_pass j ω).stopped = false) :
    runTileFreeM T st0 mass0 σ₀ A_pass k ω = clearStop (runTilePrefixM T st0 mass0 σ₀ A_pass k ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 := ih (fun j hj => hns j (by omega))
    have h2 := hns k (by omega)
    have h3 : (runTilePrefixM T st0 mass0 σ₀ A_pass k ω).spatialAlarm = false := by
      cases h : (runTilePrefixM T st0 mass0 σ₀ A_pass k ω).spatialAlarm
      · rfl
      · rw [alarm_stopped_M T st0 mass0 σ₀ A_pass ω k h] at h2; exact Bool.noConfusion h2
    have h4 : clearStop (runTilePrefixM T st0 mass0 σ₀ A_pass k ω) =
        runTilePrefixM T st0 mass0 σ₀ A_pass k ω := clearStop_eq _ (h2.trans h3.symm)
    change clearStop (stepTileExec T A_pass ω (runTileFreeM T st0 mass0 σ₀ A_pass k ω)) =
      clearStop (stepTileExec T A_pass ω (runTilePrefixM T st0 mass0 σ₀ A_pass k ω))
    rw [h1, h4]

/-- When every slot enters at mass `1`, only `portMass`, `sqrtA` and `fullG` differ from the old
entering state. -/
theorem initTileExecStateM_eq_record (T : TileConfig P H s l) (st0 : GlobalStageState H.L)
    (mass0 : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool) (ht : st0.t = T.t)
    (h1 : ∀ i ∈ T.Q_tile, i ∈ st0.activeSet → mass0 i = 1) :
    initTileExecStateM T st0 mass0 initSign =
      { initTileExecState T st0 initSign with
        portMass := (initTileExecStateM T st0 mass0 initSign).portMass
        sqrtA := (initTileExecStateM T st0 mass0 initSign).sqrtA
        fullG := (initTileExecStateM T st0 mass0 initSign).fullG } := by
  have hst : preconvertStateM T.t st0 mass0 (T.preconvSet st0) = preconvertState st0 (T.preconvSet st0) := by
    unfold preconvertStateM preconvertState
    congr 1; funext i
    split_ifs with hi
    · have hQ : i ∈ T.Q_tile := by
        have h2 := hi
        unfold TileConfig.preconvSet at h2
        split_ifs at h2 <;> exact (Finset.mem_inter.mp h2).1
      rw [h1 i hQ (preconvSet_subset_active T st0 hi), one_mul, ht]
    · rfl
  have hcur : (initTileExecStateM T st0 mass0 initSign).curSt = (initTileExecState T st0 initSign).curSt := hst
  unfold initTileExecStateM at hcur ⊢
  dsimp only at hcur ⊢
  rw [hcur]

end

end Anderson3D.OrdinaryTile

/-! ## 2. The mass-aware sweep, driven by given decisions -/

namespace Anderson3D.GapA.Exec

open scoped BigOperators
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.SweepReset
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

/-- Sweep accumulator with the port masses of the current state. -/
structure SweepAccM (L : ℕ) [NeZero L] (nT : ℕ) extends SweepAcc L nT where
  mass : Torus3D L → ℝ

/-- Initial accumulator: every site at mass `1`. -/
def SweepAccM.init {L : ℕ} [NeZero L] (nT : ℕ) (st : GlobalStageState L) : SweepAccM L nT :=
  { SweepAcc.init nT st with mass := fun _ => 1 }

variable {Ω : Type} {s : ℕ}

/-- **Discrete decision for one tile**: whether the first trial is accepted and, if not, the
all-auxiliary retry seed to be used (`none`: no retry is committed).  It is computed from stored
local data at the representative energy of a cell, not from the exact state. -/
structure TileDecision (sch : SweepSchedule P H Ω s) (k : Fin sch.nT) where
  accept : Bool
  retry : Option (TileOmega P H (sch.retryCfg k))

/-- Hard-pending failure enlargement of tile `k`: the active sites of `Q_test`. -/
def hardAddM (sch : SweepSchedule P H Ω s) (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT) :
    Finset (Torus3D H.L) :=
  (sch.cfg k).Q_test ∩ acc.st.activeSet

/-- Rollback state of tile `k` after a rejected first trial. -/
def rollbackM (sch : SweepSchedule P H Ω s) (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT) :
    GlobalStageState H.L :=
  markPending acc.st (hardAddM sch acc k)

/-- End of the first trial of tile `k` (exact run without numerical stops). -/
def mainEndM (sch : SweepSchedule P H Ω s) (ω : Ω) (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT) :
    TileExecState P H (sch.cfg k) :=
  runTileFreeM (sch.cfg k) acc.st acc.mass (sch.signOf acc.st) sch.A_pass (sch.cfg k).numSlots
    (sch.seed k ω)

/-- End of the all-auxiliary retry of tile `k` with seed `ω'`. -/
def retryEndM (sch : SweepSchedule P H Ω s) (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT)
    (ω' : TileOmega P H (sch.retryCfg k)) : TileExecState P H (sch.retryCfg k) :=
  runTileFreeM (sch.retryCfg k) (rollbackM sch acc k) acc.mass (sch.signOf (rollbackM sch acc k))
    sch.A_pass (sch.retryCfg k).numSlots ω'

/-- One tile of the mass-aware sweep under the decision `d`: a committed trial stores its final
sites and masses; without a committed trial the entering sites and masses are kept. -/
def tileStepM (sch : SweepSchedule P H Ω s) (ω : Ω) (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT)
    (d : TileDecision sch k) : SweepAccM H.L sch.nT :=
  if d.accept then
    ⟨⟨{ acc.st with site := (mainEndM sch ω acc k).curSt.site },
      acc.guards ∪ (sch.cfg k).preconvSet acc.st, acc.births, acc.failed, acc.retryFailed⟩,
      (mainEndM sch ω acc k).portMass⟩
  else
    match d.retry with
    | some ω' =>
      ⟨⟨{ rollbackM sch acc k with site := (retryEndM sch acc k ω').curSt.site }, acc.guards,
        acc.births ∪ hardAddM sch acc k, insert k acc.failed, acc.retryFailed⟩,
        (retryEndM sch acc k ω').portMass⟩
    | none =>
      ⟨⟨rollbackM sch acc k, acc.guards, acc.births ∪ hardAddM sch acc k,
        insert k acc.failed, insert k acc.retryFailed⟩, acc.mass⟩

/-- Accumulator before the `j`-th tile of the processing order. -/
def prefixAccM (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k)
    (st0 : GlobalStageState H.L) (j : ℕ) : SweepAccM H.L sch.nT :=
  (sch.order.take j).foldl (fun acc k => tileStepM sch ω acc k (d k)) (SweepAccM.init sch.nT st0)

/-- Run all tiles of the schedule in order under the decisions `d`. -/
def sweepRunM (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k)
    (st0 : GlobalStageState H.L) : SweepAccM H.L sch.nT :=
  sch.order.foldl (fun acc k => tileStepM sch ω acc k (d k)) (SweepAccM.init sch.nT st0)

/-- Post-sweep, pre-reset state: guards promoted, clock advanced to `t_{s+1}`. -/
def sweepEndM (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k)
    (st0 : GlobalStageState H.L) : GlobalStageState H.L :=
  { markPending (sweepRunM sch ω d st0).st (sweepRunM sch ω d st0).guards with
    stage := s + 1, t := H.clock (s + 1) }

lemma prefixAccM_zero (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k)
    (st0 : GlobalStageState H.L) : prefixAccM sch ω d st0 0 = SweepAccM.init sch.nT st0 := rfl

lemma prefixAccM_succ (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k)
    (st0 : GlobalStageState H.L) (j : ℕ) (hj : j < sch.order.length) :
    prefixAccM sch ω d st0 (j + 1) =
      tileStepM sch ω (prefixAccM sch ω d st0 j) sch.order[j] (d sch.order[j]) := by
  unfold prefixAccM
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hj]
  rfl

lemma prefixAccM_length (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k)
    (st0 : GlobalStageState H.L) : prefixAccM sch ω d st0 sch.order.length = sweepRunM sch ω d st0 := by
  unfold prefixAccM sweepRunM; rw [List.take_length]

/-- **At mass `q` on every active site the final mixed-clock operator is the operator of the
sweep-end state at clock `t_{s+1} = q t_s`**, i.e. the state the reset step expects. -/
theorem sweepEndM_fullOp (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k)
    (st0 : GlobalStageState H.L)
    (hq : ∀ i ∈ (sweepRunM sch ω d st0).st.activeSet, (sweepRunM sch ω d st0).mass i = P.q) :
    mixedOp (H.clock s) (sweepRunM sch ω d st0).st (sweepRunM sch ω d st0).mass =
      (sweepEndM sch ω d st0).fullOp := by
  rw [mixedOp_eq_fullOp (H.clock s) P.q (sweepRunM sch ω d st0).st
    { (sweepRunM sch ω d st0).st with stage := s + 1, t := H.clock (s + 1) } _ rfl rfl
    (H.clock_succ s) hq]
  have hd : GlobalStageState.physDiag { (sweepRunM sch ω d st0).st with
      stage := s + 1, t := H.clock (s + 1) } = (sweepEndM sch ω d st0).physDiag := by
    funext i
    unfold GlobalStageState.physDiag sweepEndM markPending
    dsimp only
    split_ifs <;> rfl
  unfold GlobalStageState.fullOp
  rw [hd]
  rfl

/-! ## 3. Schedule validity -/

/-- **Geometric validity of a sweep schedule**.
`slots_disj` makes every slot enter its tile at mass `1`; `slots_cover` makes every surviving site
leave the sweep at mass `q`. -/
structure SweepScheduleValid (sch : SweepSchedule P H Ω s) : Prop where
  /-- Every tile is processed exactly once. -/
  order_nodup : sch.order.Nodup
  order_mem : ∀ k, k ∈ sch.order
  /-- The slots of different tiles are disjoint. -/
  slots_disj : ∀ k k', k ≠ k' → Disjoint (sch.cfg k).Q_tile (sch.cfg k').Q_tile
  /-- Every site is a slot of some tile. -/
  slots_cover : ∀ x, ∃ k, x ∈ (sch.cfg k).Q_tile
  /-- The retry processes the slots of the failed tile (so they lie in its `Q_test`). -/
  retry_slots : ∀ k, (sch.retryCfg k).Q_tile = (sch.cfg k).Q_tile
  /-- `Q_test` contains the cascade range of its tile. -/
  cascade_test : ∀ k, ∀ x ∈ (sch.cfg k).Q_tile, ∀ z : Torus3D H.L,
    ResetGeom.torusLinfDist H.L x z ≤ ((sch.cfg k).B_cap + 1) * (sch.cfg k).R0 → z ∈ (sch.cfg k).Q_test

lemma SweepScheduleValid.retry_sub_test {sch : SweepSchedule P H Ω s} (h : SweepScheduleValid sch)
    (k : Fin sch.nT) : (sch.retryCfg k).Q_tile ⊆ (sch.cfg k).Q_test := by
  rw [h.retry_slots k]; exact (sch.cfg k).hslots_sub_test

end

end Anderson3D.GapA.Exec
