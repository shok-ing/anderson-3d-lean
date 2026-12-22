import Anderson3D.RunRules
import Anderson3D.GapATileMass
import Anderson3D.GapALRec
import Anderson3D.GapAPassPre

/-!
# Replay locality, interface: stored tile decisions and the stored reset map



The run has two layers.  The *stored layer* reads the records `(kind, a, ℓ, rStored, pending)`, the
masses and the saved signs in a box, forms the inverse of the box operator with `rStored` in place
of `rExact` at the representative energy of the cell, runs the trial on it and tests it with the
*middle* thresholds.  The *exact layer* (`GapATileMass`) follows the decision and tests nothing.

* `locState`, `boxRes`, `locInit`, `locRun`: the trial on stored box data.
* `RecBound`, `TrialBound`: trial records below thresholds given by three constants, and cumulative
  Woodbury divisors (`cumDivisor`) below `cD * t^-100`.  Middle: `(1, 1/2, 1/2, 1)`; outer: `(2, 3/5, 1, 2)`; the inner
  thresholds `(1/4, t^(d/2), 3/8)` are those of `tileNumFailEventK`.
  The second Laplacian record `GapAL.recLN` has the levels `1/20`, `1/10`, `1/5` (`trialFailM`, `lapN`);
  so an accepted exact trial satisfies `GapAL.LNGood`.
* `locDecision`: the `TileDecision` of the stored layer.  It is a function of the box data.
* `TileSound`: the two directions tying a decision to the exact trial at one exact state.
* `resetBoxMap`, `storedReset`: finite iteration of the box half-step map at one energy.
-/

namespace Anderson3D.GapLoc

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec
open AndersonTools

noncomputable section

/-! ## 1. Stored box data -/

/-- Placeholder record outside the box. -/
def voidSite : SiteData := ⟨.terminal, 0, 1, 0, 0, false, 0⟩

/-- State read by the stored layer: records in the box `B`, with `rExact` replaced by `rStored`, at
the energy `E`; nothing else of the global state enters. -/
def locState {L : ℕ} [NeZero L] (B : Finset (Torus3D L)) (s : ℕ) (t t0 E : ℝ)
    (rec : Torus3D L → SiteData) : GlobalStageState L where
  stage := s
  t := t
  t0 := t0
  E := E
  site := fun i => if i ∈ B then { rec i with rExact := (rec i).rStored } else voidSite

open Classical in
/-- **Trimmed box**: the sites of `B` whose
whole zero-distance class with respect to the terminal sites of `B` lies in `B`, together with all its
neighbours.  Every cut edge of the trimmed box joins two active sites. -/
def trimBox {L : ℕ} [NeZero L] (B : Finset (Torus3D L)) (st : GlobalStageState L) : Finset (Torus3D L) :=
  B.filter fun i => ∀ w, ResetGeom.collapsedDist L (st.terminalSet ∩ B) i w = 0 →
    ∀ v, ResetGeom.torusL1Dist L w v ≤ 1 → v ∈ B

/-- Inverse of the operator with clocks `mass i * t` on the trimmed box, extended by zero. -/
def boxRes {L : ℕ} [NeZero L] (B : Finset (Torus3D L)) (t : ℝ) (st : GlobalStageState L)
    (mass : Torus3D L → ℝ) : Matrix (Torus3D L) (Torus3D L) ℂ := fun i j =>
  if h : i ∈ trimBox B st ∧ j ∈ trimBox B st then
    ((mixedOp t st mass).submatrix (Subtype.val : {x // x ∈ trimBox B st} → _) Subtype.val)⁻¹ ⟨i, h.1⟩ ⟨j, h.2⟩
  else 0

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Entering state of the stored trial: the exact entering state of `locState`, with the box inverse
in place of the global inverse. -/
def locInit (T : TileConfig P H s l) (B : Finset (Torus3D H.L)) (E : ℝ)
    (rec : Torus3D H.L → SiteData) (mass : Torus3D H.L → ℝ) (sgn : Torus3D H.L → Bool) :
    TileExecState P H T :=
  let st := locState B s (H.clock s) (H.clock 0) E rec
  let m : Torus3D H.L → ℝ := fun i => if i ∈ B then mass i else 0
  let σ : Torus3D H.L → Bool := fun i => if i ∈ B then sgn i else false
  let ini := initTileExecStateM T st m σ
  { ini with fullG := boxRes B T.t ini.curSt ini.portMass }

/-- Stored trial without stops. -/
def locRun (T : TileConfig P H s l) (B : Finset (Torus3D H.L)) (E : ℝ)
    (rec : Torus3D H.L → SiteData) (mass : Torus3D H.L → ℝ) (sgn : Torus3D H.L → Bool)
    (A_pass : ℝ) (k : ℕ) (ω : TileOmega P H T) : TileExecState P H T :=
  Nat.rec (locInit T B E rec mass sgn) (fun _ prev => clearStop (stepTileExec T A_pass ω prev)) k

/-! ## 2. Thresholds -/

/-- **Cumulative Woodbury divisor** `1 + G0_SS V` of the prefix `st` with respect to the entering
state `st0`, on the set `S` of all sites edited since the start of the trial.
One comparison with the entering inverse per prefix. -/
def cumDivisor (T : TileConfig P H s l) (st0 st : TileExecState P H T) :
    Matrix {z // z ∈ st.editedSet} {z // z ∈ st.editedSet} ℂ :=
  1 + (st0.fullG.submatrix Subtype.val Subtype.val) * Matrix.diagonal fun z => st.cumDiagShift z.1

/-- Cumulative records below `cT` times the allowance, defect below `cS * t^(r-d)`, passive
increments on `K` below `cP * A_pass`. -/
structure RecBound (T : TileConfig P H s l) (A_pass cT cS cP : ℝ) (K : Finset (Torus3D H.L))
    (st : TileExecState P H T) : Prop where
  W : ∀ i ∈ T.Q_test, ∀ j ∈ T.Q_test, ‖st.recW i j‖ ≤ cT * T.t ^ Freedman.sPar
  U : ∀ i ∈ T.Q_test, ‖st.recU i‖ ≤ cT * T.t ^ Freedman.sPar
  H4 : ∀ i ∈ T.Q_test, |st.recH i| ≤ cT * T.Hscale * T.t ^ (Freedman.kPar / 4)
  S : ∀ i ∈ T.Q_test, st.recS i ≤ cS * T.t ^ (T.rExp - P.d_col)
  J : ‖st.recJ‖ ≤ cT * T.t ^ (Freedman.aStarPar / 2)
  Lf : ‖st.recL‖ ≤ cT * T.t ^ (Freedman.aStarPar / 2)
  passU : ∀ i ∈ K, ∀ j ∈ K, ‖st.recPassUnw i j‖ ≤ cP * A_pass
  passW : ∀ i ∈ K, ∀ j ∈ K, ‖st.recPassWtd i j‖ ≤ cP * A_pass

/-- Bounds on a whole trial `run`: no spatial alarm and, at every prefix, `RecBound` and a cumulative
Woodbury divisor which is invertible with inverse below `cD * t^-100`.  Passive entries are tested on
the sites of `K_0` active at entry: only their rows of the box inverse and of the global inverse are
close. -/
structure TrialBound (T : TileConfig P H s l) (A_pass cT cS cP cD : ℝ)
    (run : ℕ → TileExecState P H T) : Prop where
  no_alarm : (run T.numSlots).spatialAlarm = false
  records : ∀ k ≤ T.numSlots,
    RecBound T A_pass cT cS cP (T.K_0 ∩ (run 0).curSt.activeSet) (run k)
  div_unit : ∀ k ≤ T.numSlots, IsUnit (cumDivisor T (run 0) (run k)).det
  div_le : ∀ k ≤ T.numSlots,
    Traces.OpNormLe (cumDivisor T (run 0) (run k))⁻¹ (cD * T.t ^ (-100 : ℝ))
  lapN : ∀ k ≤ T.numSlots, ‖GapAL.recLN T (run k)‖ ≤ cT / 10 * T.t ^ (Freedman.aStarPar / 2)

/-- Acceptance test of the stored layer (middle thresholds). -/
abbrev MidBound (T : TileConfig P H s l) (A_pass : ℝ) (run : ℕ → TileExecState P H T) : Prop :=
  TrialBound T A_pass (1 / H.κ.val) (1 / (2 * H.κ.val)) (1 / (2 * H.κ.val)) H.κ.val run

/-- What an accepted decision guarantees for the exact trial (outer bounds). -/
abbrev OuterBound (T : TileConfig P H s l) (A_pass : ℝ) (run : ℕ → TileExecState P H T) : Prop :=
  TrialBound T A_pass 2 (3 / 5) 1 2 run

/-- Numerical failure event of a trial, including the second Laplacian record at the inner level.  The
stop rule and the passive clause run over the sites of `K_0` active at entry (`passSet`). -/
def trialFailM (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ)
    (initSign : Torus3D H.L → Bool) (A_pass : ℝ) : Finset (TileOmega P H T) :=
  trialFailK T (passSet T st0) st0 mass0 initSign A_pass

/-- Every state of a trial with the outer bounds satisfies `GapAL.LNGood`. -/
theorem OuterBound.lnGood {T : TileConfig P H s l} {A_pass : ℝ} {run : ℕ → TileExecState P H T}
    (h : OuterBound T A_pass run) {k : ℕ} (hk : k ≤ T.numSlots) : GapAL.LNGood T (run k) := by
  refine (h.lapN k hk).trans_lt ?_
  have : 0 < T.t ^ (Freedman.aStarPar / 2) := Real.rpow_pos_of_pos T.t_pos _
  nlinarith

/-! ## 3. The stored decision -/

/-- Auxiliary seeds in lexicographic order. -/
abbrev AuxSeed (T : TileConfig P H s l) : Type :=
  Lex ((k : Fin T.numSlots) → Fin (2 * (T.numSlots - k.val)))

/-- Tile sample of an auxiliary seed. -/
def auxOmega (T : TileConfig P H s l) (sd : AuxSeed T) : TileOmega P H T :=
  auxSeedToTileOmega T (ofLex sd)

variable {Ω : Type}

/-- Stored records after a rejected first trial: the active sites of `Q_test` become pending. -/
def rejectRec (Q : Finset (Torus3D H.L)) (rec : Torus3D H.L → SiteData) : Torus3D H.L → SiteData :=
  fun i => if i ∈ Q ∧ (rec i).kind ≠ .terminal then { rec i with pending := true } else rec i

open Classical in
/-- **Decision of the stored layer for tile `k`**: `B` box, `E` representative energy of the input
cell, `rec`, `mass`, `sgn` stored data before the tile, `ω'` sample of the first trial.  Accept if
the stored trial passes the middle test; otherwise use the first auxiliary seed whose stored retry
passes it, if there is one. -/
def locDecision (sch : SweepSchedule P H Ω s) (k : Fin sch.nT) (B : Finset (Torus3D H.L)) (E : ℝ)
    (rec : Torus3D H.L → SiteData) (mass : Torus3D H.L → ℝ) (sgn : Torus3D H.L → Bool)
    (ω' : TileOmega P H (sch.cfg k)) : TileDecision sch k where
  accept := decide (MidBound (sch.cfg k) sch.A_pass
    fun n => locRun (sch.cfg k) B E rec mass sgn sch.A_pass n ω')
  retry :=
    if hex : ∃ sd : AuxSeed (sch.retryCfg k), MidBound (sch.retryCfg k) sch.A_pass fun n =>
        locRun (sch.retryCfg k) B E (rejectRec (sch.cfg k).Q_test rec) mass sgn sch.A_pass n
          (auxOmega _ sd) then
      some (auxOmega _ (SweepCommit.firstAdmissibleAuxSeed _ hex))
    else none

/-! ## 4. Soundness of a decision -/

/-- **Two-direction soundness of the decision `d` for the exact accumulator `acc`.**  It is proved
for `d = locDecision …` at every exact state whose records in the box are the stored ones, in
particular at every energy of the cell off the stage cuts (not only at the representative). -/
structure TileSound (sch : SweepSchedule P H Ω s) (ω : Ω) (acc : SweepAccM H.L sch.nT)
    (k : Fin sch.nT) (d : TileDecision sch k) : Prop where
  /-- (a) An accepted first trial obeys the outer bounds. -/
  accept_outer : d.accept = true → OuterBound (sch.cfg k) sch.A_pass fun n =>
    runTileFreeM (sch.cfg k) acc.st acc.mass (sch.signOf acc.st) sch.A_pass n (sch.seed k ω)
  /-- (a) A committed retry obeys the outer bounds. -/
  retry_outer : d.accept = false → ∀ ω', d.retry = some ω' →
    OuterBound (sch.retryCfg k) sch.A_pass fun n =>
      runTileFreeM (sch.retryCfg k) (rollbackM sch acc k) acc.mass
        (sch.signOf (rollbackM sch acc k)) sch.A_pass n ω'
  /-- (b) A rejected first trial had a spatial alarm or an inner numerical failure. -/
  reject_event : d.accept = false →
    (runTilePrefixK (sch.cfg k) (passSet (sch.cfg k) acc.st) acc.st acc.mass (sch.signOf acc.st)
        sch.A_pass (sch.cfg k).numSlots (sch.seed k ω)).spatialAlarm = true ∨
      sch.seed k ω ∈ trialFailM (sch.cfg k) acc.st acc.mass (sch.signOf acc.st) sch.A_pass
  /-- (b) If no retry is committed, every auxiliary seed has an inner numerical failure. -/
  none_event : d.accept = false → d.retry = none → ∀ sd : AuxSeed (sch.retryCfg k),
    auxOmega _ sd ∈ trialFailM (sch.retryCfg k) (rollbackM sch acc k) acc.mass
      (sch.signOf (rollbackM sch acc k)) sch.A_pass

/-! ## 5. The stored reset -/

/-- **Box half-step map** `r ↦ r + ½ A(r) U(r)` at the energy label of `st`: at an active site `x`
the diagonal inverse entry is that of the box `B x`, with `r` as the active variables; terminal
sites are left alone.  Only the records of `st` other than `rExact`, `rStored` are used. -/
def resetBoxMap {L : ℕ} [NeZero L] (B : Torus3D L → Finset (Torus3D L)) (st : GlobalStageState L)
    (r : Torus3D L → ℂ) : Torus3D L → ℂ := fun x =>
  let G := boxRes (B x) st.t { st with site := fun i => { st.site i with rExact := r i } }
    (fun _ => 1) x x
  match (st.site x).kind with
  | .terminal => r x
  | .coupled => r x + (1 / 2 : ℂ) * Replay.A_coupled (st.site x).a st.t (r x) *
      Replay.U_coupled (st.site x).a st.t (r x) G
  | .auxiliary => r x + (1 / 2 : ℂ) * ((st.site x).ℓ : ℂ) * Replay.U_aux (st.site x).ℓ (r x) G

/-- **Stored reset**: `M` half-steps from the old stored vector, all at the one energy of `st`,
which is the representative energy of the output cell of `y` when the value at `y` is wanted. -/
def storedReset {L : ℕ} [NeZero L] (B : Torus3D L → Finset (Torus3D L)) (M : ℕ)
    (st : GlobalStageState L) (y : Torus3D L) : ℂ :=
  (resetBoxMap B st)^[M] (fun i => (st.site i).rStored) y

end

end Anderson3D.GapLoc
