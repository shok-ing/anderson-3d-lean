import Anderson3D.AugSweepIface
import Anderson3D.GapALTrialSched
import Anderson3D.GapTransLink

/-!
# The first inner violation of a trial

The run of a trial over the passive set `K` stops at the first violation of an inner threshold. `violM` is the event that
some prefix is not good in the sense of `GapAL.prefixGood`: the run has stopped, or the second Laplacian record is too
large. This is the event at which the records of the sweep are cut off. A trial in `violM` may still be committed, since
the commit asks for the outer bounds only.

* `violM_subset`: with entering passive caps `3/2 A_pass`, a violation is a spatial alarm of the stopped run or an inner
  numerical failure `GapLoc.trialFailM`.
* `viol_cond_prob`: the bound for the violations without alarm on the cylinder of an admissible history, that is,
  conditionally on what the earlier tiles have read.
-/

namespace Anderson3D.AugSweep

open scoped Matrix.Norms.L2Operator
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapAL Anderson3D.GapA.Exec
open Anderson3D.GapLoc Anderson3D.GapTrans Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapAUniform
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ} {T : TileConfig P H s l} {A : ℝ}
  {st0 : GlobalStageState H.L} {m : Torus3D H.L → ℝ} {σ : Torus3D H.L → Bool} {K : Finset (Torus3D H.L)}

open Classical in
/-- **Inner violation**: some prefix of the trial is not good. -/
def violM (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (m : Torus3D H.L → ℝ) (σ : Torus3D H.L → Bool)
    (A : ℝ) : Finset (TileOmega P H T) :=
  Finset.univ.filter fun ω => ∃ k ≤ T.numSlots,
    ¬ prefixGood T (fun j => runTilePrefixK T (passSet T st0) st0 m σ A j ω) k

open Classical in
/-- Spatial alarm of the stopped run. -/
def alarmM (T : TileConfig P H s l) (st0 : GlobalStageState H.L) (m : Torus3D H.L → ℝ) (σ : Torus3D H.L → Bool)
    (A : ℝ) : Finset (TileOmega P H T) :=
  Finset.univ.filter fun ω =>
    (runTilePrefixK T (passSet T st0) st0 m σ A T.numSlots ω).spatialAlarm = true

/-- The unweighted passive record of the stopped run is the change of the inverse. -/
lemma passU_tel (ω : TileOmega P H T) (k : ℕ) (i j : Torus3D H.L) :
    (runTilePrefixK T K st0 m σ A k ω).fullG i j = (initTileExecStateM T st0 m σ : TileExecState P H T).fullG i j +
      (runTilePrefixK T K st0 m σ A k ω).recPassUnw i j := by
  induction k with
  | zero =>
    have : (runTilePrefixK T K st0 m σ A 0 ω).recPassUnw i j = 0 := rfl
    rw [this, add_zero]; rfl
  | succ k ih =>
    have hdef : runTilePrefixK T K st0 m σ A (k + 1) ω = stepTileExecK T K A ω (runTilePrefixK T K st0 m σ A k ω) :=
      rfl
    rcases stepTileExecK_pair T K A ω (runTilePrefixK T K st0 m σ A k ω) with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ |
      ⟨pre, V, far, h1, _, _⟩
    · rw [hdef, h1]; exact ih
    · rw [hdef, h1]; exact ih
    · have e1 : (runTilePrefixK T K st0 m σ A (k + 1) ω).recPassUnw i j =
          (runTilePrefixK T K st0 m σ A k ω).recPassUnw i j +
            ((runTilePrefixK T K st0 m σ A (k + 1) ω).fullG i j - (runTilePrefixK T K st0 m σ A k ω).fullG i j) := by
        rw [hdef, h1]; rfl
      rw [e1, ih]; ring

/-- The weighted passive record of the stopped run is the weighted change, at pairs with an active site. -/
lemma passW_tel (ω : TileOmega P H T) (k : ℕ) (i j : Torus3D H.L)
    (ha : i ∈ (runTilePrefixK T K st0 m σ A k ω).curSt.activeSet ∨
      j ∈ (runTilePrefixK T K st0 m σ A k ω).curSt.activeSet) :
    (runTilePrefixK T K st0 m σ A k ω).recPassWtd i j = ((torusSpatialWeight H.L i j : ℝ) : ℂ) *
      ((runTilePrefixK T K st0 m σ A k ω).fullG i j - (initTileExecStateM T st0 m σ : TileExecState P H T).fullG i j) := by
  induction k with
  | zero =>
    have h1 : (runTilePrefixK T K st0 m σ A 0 ω).recPassWtd i j = 0 := rfl
    have h2 : (runTilePrefixK T K st0 m σ A 0 ω).fullG i j =
      (initTileExecStateM T st0 m σ : TileExecState P H T).fullG i j := rfl
    rw [h1, h2, sub_self, mul_zero]
  | succ k ih =>
    have hdef : runTilePrefixK T K st0 m σ A (k + 1) ω = stepTileExecK T K A ω (runTilePrefixK T K st0 m σ A k ω) :=
      rfl
    have hsub := stepTileExecK_active_subset T K A ω (runTilePrefixK T K st0 m σ A k ω)
    rw [← hdef] at hsub
    have ha' := ha.imp (fun h => hsub h) fun h => hsub h
    have i1 := ih ha'
    rcases stepTileExecK_pair T K A ω (runTilePrefixK T K st0 m σ A k ω) with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ |
      ⟨pre, V, far, h1, _, _⟩
    · rw [hdef, h1]; exact i1
    · rw [hdef, h1]; exact i1
    · have e1 : (runTilePrefixK T K st0 m σ A (k + 1) ω).recPassWtd i j =
          (runTilePrefixK T K st0 m σ A k ω).recPassWtd i j +
            (if i ∈ (runTilePrefixK T K st0 m σ A k ω).curSt.activeSet ∨
                j ∈ (runTilePrefixK T K st0 m σ A k ω).curSt.activeSet then
              ((torusSpatialWeight H.L i j : ℝ) : ℂ) * ((runTilePrefixK T K st0 m σ A (k + 1) ω).fullG i j -
                (runTilePrefixK T K st0 m σ A k ω).fullG i j) else 0) := by
        rw [hdef, h1]; rfl
      rw [e1, ite_eq_left ha', i1]; ring

/-- **The stopped run does not stop outside the alarm and the inner failure.** No comparison with another run is used. -/
theorem unstopped_of_cap (hA : 0 < A) (hcap : CapK A K (initTileExecStateM T st0 m σ : TileExecState P H T))
    {ω : TileOmega P H T} (hal : (runTilePrefixK T K st0 m σ A T.numSlots ω).spatialAlarm = false)
    (hω : ω ∉ trialFailK T K st0 m σ A) {k : ℕ} (hk : k ≤ T.numSlots) :
    (runTilePrefixK T K st0 m σ A k ω).stopped = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs := ih (by omega)
    have halk := alarm_monoK ω hk hal
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, _⟩ := bounds_of_not_fail hω hk
    have hchk : checkStopThresholdsK T K A (runTilePrefixK T K st0 m σ A (k + 1) ω) = false := by
      unfold checkStopThresholdsK
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨⟨⟨⟨⟨⟨⟨halk, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · push Not; exact b1
      · push Not; exact b2
      · push Not; exact b3
      · push Not; exact b4
      · exact not_le.mpr b5
      · exact not_le.mpr b6
      · rintro ⟨i, hi, j, hj, hc⟩
        obtain ⟨c1, c2⟩ := hcap i hi j hj
        obtain ⟨p1, p2⟩ := b7 i hi j hj
        have t1 := passU_tel (K := K) (st0 := st0) (m := m) (σ := σ) (A := A) ω (k + 1) i j
        rcases hc with hc | ⟨ha, hc⟩
        · have h1 := (congrArg norm t1).le.trans (norm_add_le _ _)
          linarith
        · have t2 := passW_tel ω (k + 1) i j ha
          have hw := GapTrans.weight_nonneg (H := H) i j
          rw [t2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw] at p2
          have h3 := norm_add_le ((runTilePrefixK T K st0 m σ A (k + 1) ω).fullG i j -
            (initTileExecStateM T st0 m σ : TileExecState P H T).fullG i j)
            ((initTileExecStateM T st0 m σ : TileExecState P H T).fullG i j)
          rw [sub_add_cancel] at h3
          have h4 := mul_le_mul_of_nonneg_left h3 hw
          rw [mul_add] at h4
          linarith
    have hdef : runTilePrefixK T K st0 m σ A (k + 1) ω = stepTileExecK T K A ω (runTilePrefixK T K st0 m σ A k ω) :=
      rfl
    rcases stepTileExecK_pair T K A ω (runTilePrefixK T K st0 m σ A k ω) with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ |
      ⟨_, _, _, h1, _, _⟩
    · rw [hdef, h1]; exact hs
    · rw [hdef, h1] at halk; exact Bool.noConfusion halk
    · rw [hdef, h1] at hchk ⊢; exact hchk

/-- **A violation is an alarm or an inner numerical failure.** -/
theorem violM_subset (hA : 0 < A)
    (hcap : CapK A (passSet T st0) (initTileExecStateM T st0 m σ : TileExecState P H T)) :
    violM T st0 m σ A ⊆ alarmM T st0 m σ A ∪ trialFailM T st0 m σ A := by
  classical
  intro ω hω
  obtain ⟨-, k, hk, hbad⟩ := Finset.mem_filter.1 hω
  by_contra hc
  rw [Finset.mem_union, not_or] at hc
  obtain ⟨c1, c2⟩ := hc
  have hal : (runTilePrefixK T (passSet T st0) st0 m σ A T.numSlots ω).spatialAlarm = false := by
    by_contra h
    exact c1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using h⟩)
  refine hbad ⟨unstopped_of_cap hA hcap hal c2 hk, fun j hj => ?_⟩
  have h8 := (bounds_of_not_fail (K := passSet T st0) c2 (hj.trans hk)).2.2.2.2.2.2.2
  refine h8.trans_le (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg T.t_pos.le _))

/-- **Probability of a violation without alarm, conditional on the past**: on the cylinder of an admissible history, for
the original tile law and for the trial run freely at one energy. The thresholds are chosen before the horizon. -/
theorem viol_cond_prob (P₀ : ScaleParams) (B_cap : ℕ) (hB : 100 ≤ B_cap)
    (C_pre A_pass C_tile : ℝ) (hC_pre : 1 ≤ C_pre) (hA_pass : 1 ≤ A_pass) (hC_tile : 1 ≤ C_tile)
    (hGron : scalarCwS C_pre P₀.c_r P₀.C_r P₀.c_A P₀.C_A * (22 + Real.log C_tile) * P₀.w <
      P₀.d_col / 4) :
    ∃ t_star lam_star : ℝ, 0 < t_star ∧ t_star ≤ 1 / 2 ∧ 0 < lam_star ∧
      ∀ (P : ScaleParams), fld P = fld P₀ →
        ∀ {H : HorizonConfig P} {s l : ℕ} (T : TileConfig P H s l)
        (st0 : GlobalStageState H.L) (m : Torus3D H.L → ℝ) (initSign : Torus3D H.L → Bool)
        (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (v : TileOmega P H T),
        GapACond.HistOK T st0 R0 v →
        T.B_cap ≤ B_cap → T.C_tile = C_tile → 1 ≤ T.numSlots →
        T.t ≤ t_star → H.lam ≤ lam_star → TrialIn T st0 m initSign A_pass C_pre →
        CapK A_pass (passSet T st0) (initTileExecStateM T st0 m initSign : TileExecState P H T) →
        (Anderson3D.OrdinaryTile.tileP T).eventProb
            ((violM T st0 m initSign A_pass \ alarmM T st0 m initSign A_pass) ∩
              Replay.FiniteProductSpace.cylinder R0 v) ≤
          Real.exp (-((1 / 2 : ℝ) * T.t ^ (-(Freedman.kPar / 10)))) *
            (Anderson3D.OrdinaryTile.tileP T).eventProb (Replay.FiniteProductSpace.cylinder R0 v) := by
  obtain ⟨t_star, lam_star, h0, h1, h2, h⟩ :=
    trialFail_cond_prob P₀ B_cap hB C_pre A_pass C_tile hC_pre hA_pass hC_tile hGron
  refine ⟨t_star, lam_star, h0, h1, h2, ?_⟩
  intro P hP H s l T st0 m initSign R0 v hist hBle hCt hN ht hlam hin hcap
  refine le_trans ((Anderson3D.OrdinaryTile.tileP T).eventProb_mono fun ω hω => ?_)
    (h P hP T st0 m initSign R0 v hist hBle hCt hN ht hlam hin)
  obtain ⟨hv, hc⟩ := Finset.mem_inter.1 hω
  obtain ⟨hv, hal⟩ := Finset.mem_sdiff.1 hv
  exact Finset.mem_inter.2 ⟨(Finset.mem_union.1
    (violM_subset (zero_lt_one.trans_le hA_pass) hcap hv)).resolve_left hal, hc⟩

end

end Anderson3D.AugSweep
