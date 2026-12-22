import Anderson3D.DensMaster
import Anderson3D.DensSum
import Anderson3D.DensRunFreeze

/-!
# Site densities: one stage of the finished run

* `Rows` : the hypotheses of `anderson3d_pure_AC_skeleton`, bundled. `Rows.fam`, `inp`, `geo`, `dag` : the uniform family of the finished proof, and its inputs, geometry and replay data on
  one horizon `z`.
* `stage_freezing` : off the final cuts, a site which is outside the two masks of a path length `n` has at every stage
  `j` with late clocks below the thresholds of `n` its final label, and its stored endpoint variable is the
  frozen one up to `freezeErr`, which tends to zero in `j` uniformly in the horizon, the volume and `σ`.
* `siteCuts_card_le` : the record of one site at stage `s` has at most `cellMax k σ s` cuts; `cellMax` does not depend
  on the horizon or the volume.
-/

namespace Anderson3D.Dens

open scoped BigOperators
open Set
open Anderson3D Anderson3D.StageState Anderson3D.Buf0 Anderson3D.Multiscale Anderson3D.GapC
open Anderson3D.Multiscale.MasterRepair (coreOfRun)
open Anderson3D.FullAssemblyRepaired (bandP)
open Anderson3D.FullAssemblyRepaired3
open Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapLoc Anderson3D.GapCGlue
open Anderson3D.Stage0Discharge
open AndersonTools

noncomputable section

variable {a b : ℝ} {ha : -6 < a} {hab : a ≤ b} {hb : b < 6} {k : Consts3 ha hab hb}

variable (k) in
/-- The rows of `anderson3d_pure_AC_skeleton`, bundled: the stored data and the replay data of every horizon,
with the statements which the skeleton asks for. -/
structure Rows where
  T : ∀ z : Hz k, StoredData z.I
  N : ∀ z : Hz k, z.Om → ReplayNode z.H.L z.P.Nc z.H.m → Finset ℝ
  n : ∀ z : Hz k, ReplayNode z.H.L z.P.Nc z.H.m → ℕ
  bad : ∀ z : Hz k, z.Om → Finset ℝ
  hLocal : ∀ z, LocalRow z (T z)
  hSound : ∀ z, SoundRow z (T z)
  hRetry : ∀ z, RetryRow z (T z)
  hFirst : ∀ z, FirstNearRow z (T z)
  hJoin : ∀ z, JoinRow z (T z)
  hSecond : ∀ z, SecondNearRow z (T z)
  hDag : ∀ z, DagRow z (T z) (N z) (n z)
  hTrial : ∀ z, TrialRow z (T z) (bad z)

lemma sigma_sq_le_lambdaSq (z : Hz k) : z.σ ^ 2 ≤ Replay.lambdaSq z.P.σ z.P.q z.H.m := by
  have hq := z.P.hq0
  have h1 : z.P.q ^ z.H.m ≤ 3 / 4 := z.H.hqm_le
  have h2 : 0 < z.P.q ^ z.H.m := pow_pos hq _
  change z.P.σ ^ 2 ≤ _
  unfold Replay.lambdaSq
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg z.P.σ]

/-- Error of the freezing at stage `j`. -/
def freezeErr (z : Hz k) (j : ℕ) : ℝ :=
  freezeK z.P * (stepK k / (1 - sumRho k) * sumRho k ^ j + 8 * sumRho k ^ j / (z.P.c_r ^ 2 * z.P.c_κ ^ 2))

variable (k) in
/-- Bound on the number of cuts of one site at stage `s`; it depends on `k`, `σ`, `s` only. -/
def cellMax (σ : ℝ) (s : ℕ) : ℝ :=
  Real.exp ((1 + 1 / |Real.log k.q|) * ((k.KS.C_heat_cut + 37) + (((4096 : ℕ) : ℝ) + 2) * (k.KS.C_ord_cut + 37)) *
    (1 + Real.log (1 / (σ ^ 2 * k.q ^ (s + 1)))) ^ 3)

lemma zClock_le (z : Hz k) (s : ℕ) : z.H.zClock s ≤ Real.log (1 / (z.σ ^ 2 * k.q ^ s)) := by
  have hq : 0 < k.q := by linarith [k.hq_lo]
  have hσ := z.hσ0
  have h1 : z.σ ^ 2 * k.q ^ s ≤ z.H.clock s := by
    have h := mul_le_mul_of_nonneg_right (sigma_sq_le_lambdaSq z) (pow_pos hq s).le
    exact h
  change Real.log (1 / z.H.clock s) ≤ _
  exact Real.log_le_log (one_div_pos.mpr (z.H.clock_pos s)) (one_div_le_one_div_of_le (by positivity) h1)

variable (R : Rows k)

namespace Rows

/-- The uniform family of the finished proof. -/
abbrev fam := assembledFamily3 (coreInputs3 k R.T R.N R.n R.bad R.hLocal R.hSound R.hRetry R.hFirst R.hJoin R.hSecond
  R.hDag R.hTrial) (provenance3 k R.T R.N R.n R.bad R.hLocal R.hSound R.hRetry R.hFirst R.hJoin R.hSecond R.hDag
  R.hTrial).geometry

/-- Replay data of the horizon. -/
abbrev dag (z : Hz k) :=
  dagF (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z) (R.hDag z) (R.hTrial z)

/-- Inputs of the horizon. -/
abbrev inp (z : Hz k) : RepairedStageReplayInputs z.P z.H :=
  in3 (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z)
    (R.dag z) (R.hDag z).mid

/-- Geometry of the horizon. -/
def geo (z : Hz k) : RunGeometryContract z.P z.H z.S0 (R.inp z) :=
  R.fam.geometry z.σ z.hσ0 z.hσ_lt z.H z.ht0

lemma geo_rad (z : Hz k) : (R.geo z).C_clr_rad = 1 + 60 * (Freedman.BPar : ℝ) := rfl

/-- **One stage of the finished run.** -/
theorem stage_freezing (z : Hz k) (hp : PrecSmall z.P z.H) {co cc C_V C_Y c_Y ζ θ : ℝ}
    (hM : MaskBounds (R.inp z)
      (R.geo z) co cc C_V C_Y c_Y ζ θ)
    (ω : z.Om) {E : ℝ} (hE : E ∈ Ioo z.P.u z.P.v)
    (hnc : E ∉ (repairedFinalCuts z.P z.H z.S0
      (R.inp z) ω : Set ℝ))
    {j l : ℕ} (hj : j ≤ z.H.m)
    (hth : ∀ i, j < i → i ≤ z.H.m → z.H.clock i ≤ thOrd co l ∧ z.H.clock i ≤ thClr cc l) {i : Torus3D z.H.L}
    (hi : i ∉ maskV z.P z.H (coreOfRun _ (R.geo z))
        co cc l (fullOmegaFlips ω) ∪
      maskY z.P z.H (coreOfRun _ (R.geo z)) co cc l ω) :
    (i ∈ (repairedFinalState z.P z.H z.S0
        (R.inp z) ω E).activeSet ↔
      (stRec z (R.T z) ω j E i).kind = .coupled) ∧
    (i ∈ (repairedFinalState z.P z.H z.S0
        (R.inp z) ω E).activeSet →
      ‖((repairedFinalState z.P z.H z.S0
        (R.inp z) ω E).site i).rStored -
        frozenR z.P (finRep ω i) (stRec z (R.T z) ω j E i)‖ ≤ freezeErr z j) := by
  have hpend : (repairedFinalState z.P z.H z.S0
      (R.inp z) ω E).pendingSet = ∅ := by
    rcases hM.bad ω with h | h
    · exact absurd (Finset.mem_union_right _ (by rw [h l]; exact Finset.mem_univ i)) hi
    · exact (h E hE hnc).1
  have key := fin_freeze (R.hLocal z) (R.hSound z) (R.hRetry z) (R.hFirst z) (R.hJoin z) (R.hSecond z)
    (R.dag z) (R.hDag z).mid hp
    (fun _ _ => Finset.Subset.refl _) ω hE hnc hpend hj (i := i)
    (fun j' h1 h2 hm => hi (hM.mark ω l j' i (by omega) h2 (hth j' h1 h2).1 (hth j' h1 h2).2 hm))
  refine ⟨key.1, fun h => (key.2 h).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (add_le_add (stepBd_sum_le z j z.H.m) ?_) (freezeK_nonneg _)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (clock_pow_le z j) (by norm_num)) (by positivity)

/-- The number of cells of one site at stage `s`. -/
lemma siteCuts_card (z : Hz k) (ω : z.Om) (s : Fin z.H.m) (i : Torus3D z.H.L) :
    (siteCuts z (R.T z) ω s.val i).card ≤ Replay.treeBound
      (stageReplayDAG z.H.L z.P.Nc z.H.m (replayStepRadius z.P z.H))
      (R.dag z).dagBound (.prelimReset s i) :=
  Dens.siteCuts_card (R.hLocal z) (R.dag z) (R.hDag z).mid ω s i
    ((R.dag z).hdag_step ω)

/-- **The number of cuts of one site at stage `s` is bounded uniformly in the horizon and the volume.** -/
theorem siteCuts_card_le (z : Hz k) (ω : z.Om) (s : Fin z.H.m) (i : Torus3D z.H.L) :
    ((siteCuts z (R.T z) ω s.val i).card : ℝ) ≤ cellMax k z.σ s.val := by
  have h1 := R.siteCuts_card z ω s i
  set G := R.dag z
  obtain ⟨h0, h2⟩ := stageReplayDAG_cubic_log_treeBound z.P z.H G.dagBound G.hdagBound_pos k.KS.hCord_nn
    k.KS.hCheat_nn G.hdagBound_ord G.hdagBound_heat
  have h3 := (h2 (j := s.val + 1) (.prelimReset s i) le_rfl).1
  have hpos : (0 : ℝ) < (Replay.treeBound (stageReplayDAG z.H.L z.P.Nc z.H.m (replayStepRadius z.P z.H))
      G.dagBound (.prelimReset s i) : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mp (Replay.treeBound_pos _ _ G.hdagBound_pos _))
  have h4 := (Real.log_le_iff_le_exp hpos).mp h3
  refine (Nat.cast_le.mpr h1).trans (h4.trans (Real.exp_le_exp.mpr ?_))
  refine mul_le_mul_of_nonneg_left ?_ h0
  have hz := zClock_nonneg z.P z.H (s.val + 1)
  exact pow_le_pow_left₀ (by linarith) (by linarith [zClock_le z (s.val + 1)]) 3

end Rows

end

end Anderson3D.Dens

