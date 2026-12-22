import Anderson3D.GapAPreTileRows
import Anderson3D.GapAPreVol
import Anderson3D.GapALTrialGood

/-!
# Part A, retry trial: `TrialIn` from the data at entry

For any tile configuration, so for both trial kinds.

* `reached_prefix`: every unstopped prefix of the run over `K` is reached by a `StepPath`: the steps
  before the trial, the preconversion, the slots.
* `metricK_prefix`, `metricK_prefix_allAux`: `MetricOK` at the unstopped prefixes.
* `trialIn_of_entry`: `GapAPass.TrialIn` from the data at entry, the metric bound and the form records
  along these paths. The records are a hypothesis; they are asked at good prefixes only.
-/

namespace Anderson3D.OrdinaryTile.GapARetry

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapA.Exec
open Anderson3D.GapALegal Anderson3D.GapALegalForm Anderson3D.GapAL Anderson3D.GapAJoin
open Anderson3D.OrdinaryTile.GapAPre Anderson3D.OrdinaryTile.GapAPass
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- Steps before the trial, then the trial with sample `ω`. -/
def trialPath (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (mass0 : Torus3D H.L → ℝ)
    (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (n₀ : ℕ) (M : ℕ → MassState H.L) (ω : TileOmega P H T) :
    ℕ → MassState H.L :=
  joinPath n₀ M (trialSeq T st0 mass0 σ₀ A_pass ω (M n₀))

section Reach

variable {T : TileConfig P H s l} {st0 : GlobalStageState H.L} {mass0 : Torus3D H.L → ℝ}
  {σ₀ : Torus3D H.L → Bool} {A_pass : ℝ}

lemma noAlarm_of_unstopped {K : Finset (Torus3D H.L)} {ω : TileOmega P H T} {k : ℕ}
    (h : (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω).stopped = false) :
    (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω).spatialAlarm = false := by
  cases ha : (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω).spatialAlarm with
  | false => rfl
  | true => rw [alarm_stoppedK T st0 mass0 σ₀ A_pass ω k ha] at h; cases h

/-- **Every unstopped prefix is reached by a path of steps.** -/
theorem reached_prefix {c : SiteConst} (hMa : Replay.reportMag P.σ P.q H.m (s + 1) ≤ c.Ma)
    (hS : SlotsFresh c T st0 mass0) {hz : Torus3D H.L → Bool} {st_in : GlobalStageState H.L}
    {n₀ : ℕ} {M : ℕ → MassState H.L} (hleg : LegalStageBoundary P H hz st_in)
    (hst : st_in.stage = s) (h0 : (M 0).Matches st_in) (ht0 : (M 0).t = H.clock s)
    (hP : StepPath st_in.activeSet n₀ M (c.ηc T.t) c.εc)
    (hB : (M n₀).Same (ofAcc T.t st0 mass0)) (K : Finset (Torus3D H.L)) (ω : TileOmega P H T)
    (k : ℕ) (hk : k ≤ T.numSlots)
    (hstop : (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω).stopped = false) :
    Reached T (runTilePrefixK T K st0 mass0 σ₀ A_pass k ω) hz st_in (n₀ + (k + 1))
      (trialPath T st0 mass0 σ₀ A_pass n₀ M ω) (c.ηc T.t) c.εc := by
  have hal := noAlarm_of_unstopped hstop
  have he := runTilePrefixK_eq_free T st0 mass0 σ₀ A_pass ω hstop
  rw [he] at hal ⊢
  obtain ⟨h1, h2⟩ := trial_path hMa hS hP hB k hk hal
  have e0 : trialPath T st0 mass0 σ₀ A_pass n₀ M ω 0 = M 0 := by
    unfold trialPath joinPath; exact ite_eq_left (Nat.zero_le _)
  exact ⟨hleg, hst, by rw [e0]; exact h0, by rw [e0]; exact ht0, h1, h2⟩

end Reach

/-! ### The metric bound -/

section Metric

variable {Ω : Type} {sch : SweepSchedule P H Ω s} {ω : Ω} {d : ∀ k, TileDecision sch k}
  {st_in : GlobalStageState H.L} {B N : ℕ}

/-- The metric bound at the unstopped prefixes, for a configuration on the slots of tile `j`. -/
theorem metricK_prefix (h : MetricSweep sch ω d st_in B N) {j : ℕ} (hj : j < sch.order.length)
    (T : TileConfig P H s l) (hQ : T.Q_tile ⊆ (sch.cfg sch.order[j]).Q_tile) (hcap : T.B_cap ≤ B)
    {st1 : GlobalStageState H.L}
    (hsub : st1.terminalSet ⊆ (prefixAccM sch ω d st_in j).st.terminalSet)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (K : Finset (Torus3D H.L))
    (k : ℕ) (ωT : TileOmega P H T)
    (hstop : (runTilePrefixK T K st1 mass0 σ₀ A_pass k ωT).stopped = false) :
    MetricOK (2 * P.C_met * T.t ^ (-(103 / 100 : ℝ)))
      (runTilePrefixK T K st1 mass0 σ₀ A_pass k ωT) := by
  have hal := noAlarm_of_unstopped hstop
  obtain ⟨A₀, hA⟩ := run_big k hstop
  have e := hA A₀ le_rfl k le_rfl
  rw [← e] at hal ⊢
  exact metricOK_prefix h hj T hQ hcap hsub mass0 σ₀ A₀ k ωT hal

/-- The same for an all-auxiliary trial: no new terminal, so no condition on slots or caps. -/
theorem metricK_prefix_allAux (h : MetricSweep sch ω d st_in B N) {j : ℕ}
    (hj : j < sch.order.length) (T : TileConfig P H s l) (hall : T.allAux = true)
    {st1 : GlobalStageState H.L}
    (hsub : st1.terminalSet ⊆ (prefixAccM sch ω d st_in j).st.terminalSet)
    (mass0 : Torus3D H.L → ℝ) (σ₀ : Torus3D H.L → Bool) (A_pass : ℝ) (K : Finset (Torus3D H.L))
    (k : ℕ) (ωT : TileOmega P H T)
    (hstop : (runTilePrefixK T K st1 mass0 σ₀ A_pass k ωT).stopped = false) :
    MetricOK (2 * P.C_met * T.t ^ (-(103 / 100 : ℝ)))
      (runTilePrefixK T K st1 mass0 σ₀ A_pass k ωT) := by
  obtain ⟨A₀, hA⟩ := run_big k hstop
  rw [← hA A₀ le_rfl k le_rfl]
  exact metricOK_prefix_allAux h hj T hall hsub mass0 σ₀ A₀ k ωT

end Metric

/-! ### `TrialIn` -/

/-- **`TrialIn` from the data at entry**, for both trial kinds. -/
theorem trialIn_of_entry {T : TileConfig P H s l} {st0 : GlobalStageState H.L}
    {mass0 : Torus3D H.L → ℝ} {σ₀ : Torus3D H.L → Bool}
    {K : RowConst} {Rc : RunConst} {A_pass C0 R η C_e c₁ C_m C_pre : ℝ}
    (hT : TileFits T K Rc A_pass C0 R η) (hCe : 0 ≤ C_e) (hPc : PreConst P K T.t C0 C_e c₁ C_m C_pre)
    (hF : FormConst P C_pre) (hG : TileGeom T)
    (hE : EntryData T K Rc A_pass C0 R η C_e σ₀ st0 mass0)
    (h2 : ∀ x ∈ st0.activeSet, mass0 x = 1 ∨ mass0 x = P.q)
    (hvol : (H.L : ℝ) ^ 3 / C_pre + (T.K_0.card : ℝ) ≤ (st0.activeSet.card : ℝ))
    (hmet : ∀ (ω : TileOmega P H T) (k : ℕ),
      (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass k ω).stopped = false →
      MetricOK K.b (runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass k ω))
    (hdef : ∀ i ∈ T.Q_test, i ∈ (initTileExecStateM T st0 mass0 σ₀).curSt.activeSet →
      TrialUpdates.weightedDefectS (tilePhysH T (initTileExecStateM T st0 mass0 σ₀))
        (tileDiagU T (initTileExecStateM T st0 mass0 σ₀)) i ≤ C_pre * T.M0)
    {c : SiteConst} (hMa : Replay.reportMag P.σ P.q H.m (s + 1) ≤ c.Ma)
    (hS : SlotsFresh c T st0 mass0) {hz : Torus3D H.L → Bool} {st_in : GlobalStageState H.L}
    {n₀ : ℕ} {M : ℕ → MassState H.L} (hleg : LegalStageBoundary P H hz st_in)
    (hst : st_in.stage = s) (h0 : (M 0).Matches st_in) (ht0 : (M 0).t = H.clock s)
    (hP : StepPath st_in.activeSet n₀ M (c.ηc T.t) c.εc)
    (hB : (M n₀).Same (ofAcc T.t st0 mass0)) {ε_L : ℝ} (hsm : FormSmall T c.εc ε_L)
    (hR : ∀ (ω : TileOmega P H T) (k : ℕ), k < T.numSlots →
      prefixGood T (fun j => runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass j ω) k →
      EnergyRecords P st_in (n₀ + (k + 1)) (trialPath T st0 mass0 σ₀ A_pass n₀ M ω) P.C_broad
        ((P.c_r / P.C_A) ^ 2) ε_L) :
    GapAPass.TrialIn T st0 mass0 σ₀ A_pass C_pre where
  pre := fun k hk ω hg => by
    have hstop0 := runTilePrefixK_unstopped_of_le T st0 mass0 σ₀ A_pass ω (Nat.zero_le k) hg.1
    have hg0 : prefixGood T
        (fun j => runTilePrefixK T (passSet T st0) st0 mass0 σ₀ A_pass j ω) 0 :=
      ⟨hstop0, fun j hj => hg.2 j (hj.trans (Nat.zero_le k))⟩
    exact prestateKS_prefix hT hCe hPc hF hG hE h2 (fun v hv h => preSiteM_slot v hv h) hvol (hmet ω 0 hstop0) ω k hk.le hg
      (hmet ω k hg.1)
      (reached_prefix hMa hS hleg hst h0 ht0 hP hB _ ω 0 (Nat.zero_le _) hstop0)
      (reached_prefix hMa hS hleg hst h0 ht0 hP hB _ ω k hk.le hg.1)
      (hR ω 0 (by omega) hg0) (hR ω k hk hg) hsm
  entry := hdef

end

end Anderson3D.OrdinaryTile.GapARetry
