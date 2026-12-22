import Anderson3D.GapAPreKS
import Anderson3D.GapAJoinMetric

/-!
# Part A, prefix legality: the active volume at the entry of a real tile

`MetricSweep.active`: at least `11/12` of the sites are active before every tile of a sweep, from
the installation cover of the terminals. `volume_entry`: the volume hypothesis of
`prestateKS_prefix`, for the accumulator state or a state with no further terminal.
-/

namespace Anderson3D.OrdinaryTile.GapAPre

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.GapAJoin Anderson3D.GapA.Exec Anderson3D.GapC Anderson3D.GapC.Geo
open Anderson3D.GapCLegal AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s}
  {ω : Ω} {d : ∀ k, TileDecision sch k} {st0 : GlobalStageState H.L} {B N : ℕ}

/-- **Active fraction before tile `j`**: at least `11/12` of the sites. -/
theorem metricSweep_active (h : MetricSweep sch ω d st0 B N) {j : ℕ} (hj : j < sch.order.length) :
    11 * H.L ^ 3 ≤ 12 * (prefixAccM sch ω d st0 j).st.activeSet.card := by
  have hR := stageRooted_extend h.cap h.nodup h.alarm hj
    (T_out := (prefixAccM sch ω d st0 j).st.terminalSet)
    ⟨∅, sparseRoots_empty _ _ _ _, fun _ hv hv0 => absurd hv hv0⟩
  have hO : OrdInstall H.L (stdScales H (swCord B N) (swSep P.q)) (s + 1) st0.terminalSet
      (prefixAccM sch ω d st0 j).st.terminalSet :=
    RootedInstall.ordInstall (n := sch.nT) ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl,
      h.overlap⟩ h.small hR
  exact cover_active_strong h.num h.hs _
    ((sweep_cover h.hs h.cover hO).mono (midIndex_sub_outIndex H (s + 1)) (le_refl _))

/-- The cascade range is a small part of the torus. -/
lemma K0_volume {l : ℕ} (T : TileConfig P H s l) (hs : s ≤ H.m)
    (hsm : T.C_tile * T.t ^ (20 : ℝ) ≤ 1 / 2) : (T.K_0.card : ℝ) ≤ (H.L : ℝ) ^ 3 / 2 := by
  have ht := T.t_pos
  have h1 : T.t ^ (-20 : ℝ) ≤ (H.L : ℝ) :=
    (Real.rpow_le_rpow_of_nonpos (H.clock_pos _) (clock_antitone H hs) (by norm_num)).trans
      H.hL_ge_tm20
  have h2 : T.t ^ (-60 : ℝ) ≤ (H.L : ℝ) ^ 3 := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg ht.le _) h1 3
    rwa [← Real.rpow_natCast, ← Real.rpow_mul ht.le, show (-20 : ℝ) * ((3 : ℕ) : ℝ) = -60 by
      norm_num] at h
  have h3 : T.t ^ (-40 : ℝ) = T.t ^ (20 : ℝ) * T.t ^ (-60 : ℝ) := by
    rw [← Real.rpow_add ht]; norm_num
  calc (T.K_0.card : ℝ) ≤ T.C_tile * T.t ^ (-40 : ℝ) := T.hK0_card
    _ = T.C_tile * T.t ^ (20 : ℝ) * T.t ^ (-60 : ℝ) := by rw [h3]; ring
    _ ≤ 1 / 2 * (H.L : ℝ) ^ 3 :=
        mul_le_mul hsm h2 (Real.rpow_nonneg ht.le _) (by norm_num)
    _ = _ := by ring

/-- **The volume hypothesis at the entry of a trial.** -/
theorem volume_entry (h : MetricSweep sch ω d st0 B N) {j : ℕ} (hj : j < sch.order.length)
    {l : ℕ} (T : TileConfig P H s l) (hsm : T.C_tile * T.t ^ (20 : ℝ) ≤ 1 / 2) {C_pre : ℝ}
    (hC : 11 ≤ C_pre) {st1 : GlobalStageState H.L}
    (hsub : st1.terminalSet ⊆ (prefixAccM sch ω d st0 j).st.terminalSet) :
    (H.L : ℝ) ^ 3 / C_pre + (T.K_0.card : ℝ) ≤ (st1.activeSet.card : ℝ) := by
  have h1 : (11 : ℝ) * (H.L : ℝ) ^ 3 ≤ 12 * ((prefixAccM sch ω d st0 j).st.activeSet.card : ℝ) := by
    exact_mod_cast metricSweep_active h hj
  have h2 : (prefixAccM sch ω d st0 j).st.activeSet ⊆ st1.activeSet := by
    intro v hv
    by_contra hn
    have h3 : v ∈ st1.terminalSet := by
      simpa [GlobalStageState.activeSet, GlobalStageState.terminalSet] using hn
    have h4 := hsub h3
    simp [GlobalStageState.activeSet, GlobalStageState.terminalSet] at hv h4
    exact hv h4
  have h5 : ((prefixAccM sch ω d st0 j).st.activeSet.card : ℝ) ≤ st1.activeSet.card := by
    exact_mod_cast Finset.card_le_card h2
  have h6 := K0_volume T h.hs.le hsm
  have hL : (0 : ℝ) ≤ (H.L : ℝ) ^ 3 := by positivity
  have h7 : (H.L : ℝ) ^ 3 / C_pre ≤ (H.L : ℝ) ^ 3 / 11 :=
    div_le_div_of_nonneg_left hL (by norm_num) hC
  linarith

end

end Anderson3D.OrdinaryTile.GapAPre
