import Anderson3D.BdryStage

/-!
# The augmented sweep: properties of the run that the estimate uses

The one-sweep estimate uses three properties of the construction. This file states them. They are proved for the
finished run in `exists_finR2`, `finR8` and `finR9` (modules `AugRun*`). Each one speaks about one stage at one sample and one
energy, for an arbitrary schedule and arbitrary decisions, so it also applies to a run with other rules.

* `PreCaps T C st`, `CommittedCaps sch ω d st0 C`: (R2) at every prefix of every committed trial.
* `RemovedLe C st st'`: (R8), the density of the sites removed in one stage.
* `ResetClose C st se st'`: (R9), the rows of the inverse and the moduli through resets and clearing. `se` is the
  state at the end of the sweep.

`FinR2 k`, `FinR8 k`, `FinR9 k` are the statements for the finished run `Dens.run3`, with one constant for each choice
`k` of the constants of the proof: the constant does not depend on the disorder, the horizon or the volume.
This file itself proves only that the properties are monotone in the constant.
-/

namespace Anderson3D.AugSweep

open scoped BigOperators Matrix
open Set
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.FullAssemblyRepaired3
open Anderson3D.GapAReset2 Anderson3D.GapCGlue Anderson3D.Dens
open Anderson3D.Multiscale.MasterRepair3 (FamAcc)
open AndersonTools

noncomputable section

section Defs

variable {P : ScaleParams} {H : HorizonConfig P} {s : ℕ}

/-- The final exponent `a₂ = a_*/4` of the one-stage estimate. -/
def rateExp : ℝ := Freedman.aStarPar / 4

/-- **(R2)** Bounds at one state of a trial. The fourth sum is not needed here: these bounds are used for retries and
for trials in the exceptional event. -/
structure PreCaps {l : ℕ} (T : TileConfig P H s l) (C : ℝ) (st : TileExecState P H T) : Prop where
  /-- `fullG` is the inverse of the exact operator of this state -/
  inv : tilePhysOp T st * st.fullG = 1
  symm : st.fullGᵀ = st.fullG
  /-- mass `1` before the visit, at least `q` always -/
  mass_rem : ∀ i ∈ st.remSlots, i ∈ st.curSt.activeSet → st.portMass i = 1
  mass : ∀ i ∈ st.curSt.activeSet, P.q ≤ st.portMass i ∧ st.portMass i ≤ 1
  r_im : ∀ i ∈ st.curSt.activeSet, C⁻¹ ≤ (st.curSt.site i).rExact.im
  r_norm : ∀ i ∈ st.curSt.activeSet, ‖(st.curSt.site i).rExact‖ ≤ C
  A_lo : ∀ i ∈ st.curSt.activeSet, C⁻¹ ≤ ‖tileSiteA T st i‖
  A_hi : ∀ i ∈ st.curSt.activeSet, ‖tileSiteA T st i‖ ≤ C
  entry : ∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet, ‖st.fullG i j‖ ≤ C
  /-- the lag: the diagonal entries are close to their reset values -/
  lag : ∀ i ∈ st.curSt.activeSet, ‖tileDiagU T st i‖ ≤ C * T.t ^ Freedman.aStarPar
  decay : ∀ i ∈ st.curSt.activeSet, ∀ j ∈ st.curSt.activeSet,
    ‖st.fullG i j‖ ≤ (C / T.t) *
      Real.exp (-(T.t / C) * max 0 ((ResetGeom.torusL1Dist H.L i j : ℝ) / 2 - C * T.t ^ (-1.03 : ℝ)))

/-- **(R2)** `PreCaps` at every prefix of every committed trial of the sweep, first trial or retry. -/
structure CommittedCaps {Ω : Type} (sch : SweepSchedule P H Ω s) (ω : Ω) (d : ∀ k, TileDecision sch k)
    (st0 : GlobalStageState H.L) (C : ℝ) : Prop where
  first : ∀ j (hj : j < sch.order.length), (d sch.order[j]).accept = true →
    ∀ n ≤ (sch.cfg sch.order[j]).numSlots,
      PreCaps (sch.cfg sch.order[j]) C
        (runTileFreeM (sch.cfg sch.order[j]) (prefixAccM sch ω d st0 j).st (prefixAccM sch ω d st0 j).mass
          (sch.signOf (prefixAccM sch ω d st0 j).st) sch.A_pass n (sch.seed sch.order[j] ω))
  retry : ∀ j (hj : j < sch.order.length), (d sch.order[j]).accept = false →
    ∀ ω', (d sch.order[j]).retry = some ω' → ∀ n ≤ (sch.retryCfg sch.order[j]).numSlots,
      PreCaps (sch.retryCfg sch.order[j]) C
        (runTileFreeM (sch.retryCfg sch.order[j]) (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j])
          (prefixAccM sch ω d st0 j).mass
          (sch.signOf (rollbackM sch (prefixAccM sch ω d st0 j) sch.order[j])) sch.A_pass n ω')

/-- **(R8)** From the stage state `st` to the next one `st'` no site becomes active, and the density of the removed
sites is at most `C t^(3u)`. -/
structure RemovedLe {L : ℕ} [NeZero L] (C : ℝ) (st st' : GlobalStageState L) : Prop where
  sub : st'.activeSet ⊆ st.activeSet
  card : ((st.activeSet \ st'.activeSet).card : ℝ) ≤ C * st.t ^ (3 * Freedman.uPar) * (L : ℝ) ^ 3

/-- **(R9)** `st`: entering state of the stage, `se`: end of the sweep, `st'`: next stage state. All rows and columns
are those of the sites active in `st'`. -/
structure ResetClose {L : ℕ} [NeZero L] (C : ℝ) (st se st' : GlobalStageState L) : Prop where
  sub : st'.activeSet ⊆ se.activeSet
  /-- `√t ‖(g₊ - g^e)_{i,·}‖₂ ≤ C t^a₂` -/
  row : ∀ i ∈ st'.activeSet,
    st.t * ∑ j ∈ st'.activeSet, ‖st'.fullRes i j - se.fullRes i j‖ ^ 2 ≤ (C * st.t ^ rateExp) ^ 2
  row_se : ∀ i ∈ st'.activeSet, st.t * ∑ j ∈ st'.activeSet, ‖se.fullRes i j‖ ^ 2 ≤ C ^ 2
  row_st' : ∀ i ∈ st'.activeSet, st.t * ∑ j ∈ st'.activeSet, ‖st'.fullRes i j‖ ^ 2 ≤ C ^ 2
  /-- moduli, through the sweep and through the resets -/
  A_sweep : ∀ i ∈ st'.activeSet, |‖se.siteA i‖ - ‖st.siteA i‖| ≤ C * st.t ^ rateExp
  A_reset : ∀ i ∈ st'.activeSet, |‖st'.siteA i‖ - ‖se.siteA i‖| ≤ C * st.t ^ rateExp

theorem RemovedLe.mono {L : ℕ} [NeZero L] {C C' : ℝ} {st st' : GlobalStageState L} (h : RemovedLe C st st')
    (hC : C ≤ C') (ht : 0 ≤ st.t) : RemovedLe C' st st' :=
  ⟨h.sub, h.card.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ht _)) (by positivity))⟩

theorem ResetClose.mono {L : ℕ} [NeZero L] {C C' : ℝ} {st se st' : GlobalStageState L} (h : ResetClose C st se st')
    (h0 : 0 ≤ C) (hC : C ≤ C') (ht : 0 ≤ st.t) : ResetClose C' st se st' := by
  have h1 : C * st.t ^ rateExp ≤ C' * st.t ^ rateExp := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ht _)
  have h2 : 0 ≤ C * st.t ^ rateExp := mul_nonneg h0 (Real.rpow_nonneg ht _)
  exact ⟨h.sub, fun i hi => (h.row i hi).trans (pow_le_pow_left₀ h2 h1 2),
    fun i hi => (h.row_se i hi).trans (pow_le_pow_left₀ h0 hC 2),
    fun i hi => (h.row_st' i hi).trans (pow_le_pow_left₀ h0 hC 2),
    fun i hi => (h.A_sweep i hi).trans h1, fun i hi => (h.A_reset i hi).trans h1⟩

end Defs

/-! ## The three statements for the finished run -/

section Finished

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6}

/-- **(R2) for the finished run**, off its cuts. -/
def FinR2 (k : Consts3 ha hab hb) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : Hz k) (T : StoredData z.I) (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T)
    (h3 : FirstNearRow z T) (h4 : JoinRow z T) (h5 : SecondNearRow z T)
    (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om) (n : ℕ) (hn : n + 1 ≤ z.H.m),
    ∀ E ∈ Ioo z.P.u z.P.v, E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ) →
      let st := (run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state
      CommittedCaps ((Ex3 z T).sched ⟨n, hn⟩) ω ((Ex3 z T).dec ω ⟨n, hn⟩ st E) (st E) C

/-- **(R8) for the finished run**, off its cuts. -/
def FinR8 (k : Consts3 ha hab hb) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : Hz k) (T : StoredData z.I) (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T)
    (h3 : FirstNearRow z T) (h4 : JoinRow z T) (h5 : SecondNearRow z T)
    (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om) (n : ℕ) (hn : n + 1 ≤ z.H.m),
    ∀ E ∈ Ioo z.P.u z.P.v, E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ) →
      RemovedLe C ((run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state E)
        ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).state E)

/-- **(R9) for the finished run**, off its cuts, at late stages. Before the late stages a coupled site may flip and
survive, and then its modulus may change by more. -/
def FinR9 (k : Consts3 ha hab hb) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : Hz k) (T : StoredData z.I) (L : LocalRow z T) (h1 : SoundRow z T) (h2 : RetryRow z T)
    (h3 : FirstNearRow z T) (h4 : JoinRow z T) (h5 : SecondNearRow z T)
    (G : SweepDagData z.P z.H (privSpace z.I) (privSite z.I) k.KS) (ω : z.Om) (n : ℕ) (hn : n + 1 ≤ z.H.m),
    1 ≤ n → z.H.clock n ^ Freedman.aPar < z.H.lam →
    ∀ E ∈ Ioo z.P.u z.P.v, E ∉ ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).cuts : Set ℝ) →
      let st := (run3 L h1 h2 h3 h4 h5 G ω n (Nat.le_of_succ_le hn)).state
      ResetClose C (st E) (execSweepStateM (Ex3 z T) ω ⟨n, hn⟩ st E)
        ((run3 L h1 h2 h3 h4 h5 G ω (n + 1) hn).state E)

end Finished

end

end Anderson3D.AugSweep
