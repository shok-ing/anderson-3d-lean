import Anderson3D.BdrySweep
import Anderson3D.GapAExec2Outcome
import Anderson3D.GapALegalRowStage

/-!
# Boundary values, part 3: the condition `NoFlip` is a condition on two planned signs

In the exact run a site which stays coupled keeps its entering report until its slot, and then
gets the report of the next clock with the planned next sign `τ' i`. If `τ' i = τ i` the report moves
by `reportStep = t_s (1 - q) / |a_{s+1}|`, of the order of the clock.

* `noFlip_of_sign`: `τ i = τ' i` gives `NoFlip` with `reportStep`.
* `sweep_green_change`: the change of the full inverse over an ordinary sweep, at two survivors whose
  planned signs do not change.
-/

namespace Anderson3D.Bdry

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s : ℕ}

/-- Change of the report between two clocks at a constant sign. -/
def reportStep (P : ScaleParams) (H : HorizonConfig P) (s : ℕ) : ℝ :=
  (1 - P.q) * H.clock s / Replay.reportMag P.σ P.q H.m (s + 1)

lemma reportStep_nonneg : 0 ≤ reportStep P H s :=
  div_nonneg (mul_nonneg (by linarith [P.hq_lt1]) (H.clock_pos s).le)
    (reportMag_pos P H (by omega)).le

/-- The magnitudes of two successive reports differ by at most `reportStep`. -/
lemma reportMag_step : |Replay.reportMag P.σ P.q H.m (s + 1) - Replay.reportMag P.σ P.q H.m s| ≤
    reportStep P H s := by
  have h1 := stage_reportMag_sq H (P := P) s
  have h2 := stage_reportMag_sq H (P := P) (s + 1)
  rw [H.clock_succ s] at h2
  have hp : 0 < Replay.reportMag P.σ P.q H.m (s + 1) := reportMag_pos P H (by omega)
  have h0 : 0 ≤ Replay.reportMag P.σ P.q H.m s := Real.sqrt_nonneg _
  set x := Replay.reportMag P.σ P.q H.m (s + 1)
  set y := Replay.reportMag P.σ P.q H.m s
  have hq : 0 ≤ (1 - P.q) * H.clock s := mul_nonneg (by linarith [P.hq_lt1]) (H.clock_pos s).le
  have h3 : (x - y) * (x + y) = (1 - P.q) * H.clock s := by nlinarith
  have h4 : 0 ≤ x - y := by
    by_contra hc
    nlinarith [mul_pos (neg_pos.2 (not_le.1 hc)) (by linarith : 0 < x + y)]
  unfold reportStep
  rw [abs_of_nonneg h4, le_div_iff₀ hp]
  nlinarith

variable {Ω : Type} {sch : SweepSchedule P H Ω s} {ω : Ω} {d : ∀ k, TileDecision sch k}
  {st0 : GlobalStageState H.L} {τ τ' η : Torus3D H.L → Bool}

/-- **No sign reversal: a condition on the planned signs `τ i`, `τ' i` only.** -/
theorem noFlip_of_sign (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' η)
    (hC : TrialsCommitted sch ω d st0) {i : Torus3D H.L} (hi : τ i = τ' i)
    (hcons : (st0.site i).kind = .coupled →
      (st0.site i).a ^ 2 + H.clock s = Replay.lambdaSq P.σ P.q H.m) :
    NoFlip sch ω d st0 i (reportStep P H s) := by
  intro k hk hc
  have hS := stepSite_prefixAccM sch ω d st0 τ τ' η hV hT hC k hk i
  change ((prefixAccM sch ω d st0 (k + 1)).st.site i).kind = .coupled at hc
  change |((prefixAccM sch ω d st0 (k + 1)).st.site i).a -
    ((prefixAccM sch ω d st0 k).st.site i).a| ≤ _
  generalize (prefixAccM sch ω d st0 (k + 1)).st.site i = new at hS hc ⊢
  generalize (prefixAccM sch ω d st0 k).st.site i = cur at hS ⊢
  cases hS with
  | flag p hp hk' =>
    change |cur.a - cur.a| ≤ _
    rw [sub_self, abs_zero]; exact reportStep_nonneg
  | coup hk' p₀ p h0 =>
    rw [h0]
    change |(coupUpd P H s (st0.site i) (τ i) (xor (τ i) (τ' i))).a - (st0.site i).a| ≤ _
    have ha : (coupUpd P H s (st0.site i) (τ i) (xor (τ i) (τ' i))).a =
        Anderson3D.signVal (τ i) * Replay.reportMag P.σ P.q H.m (s + 1) := by
      change Anderson3D.signVal (xor (τ i) (xor (τ i) (τ' i))) * _ = _
      rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, hi]
    have hb := eq_reportVal_of_cons H (hcons hk')
    rw [hT.entry i hk'] at hb
    rw [ha, hb]
    unfold Replay.reportVal
    rw [← mul_sub, abs_mul]
    have hs1 : |Anderson3D.signVal (τ i)| = 1 := by cases τ i <;> simp [Anderson3D.signVal]
    rw [hs1, one_mul]
    exact reportMag_step
  | aux hk' p₀ h0 ξ p =>
    have := auxUpd_kind (P := P) (t := H.clock s) (ξ := ξ) hk'
    rw [show (withP (auxUpd P (H.clock s) (preconvertSite (H.clock s) (st0.site i)) ξ) p).kind =
      .auxiliary from this] at hc
    cases hc
  | term hk' sd h1 h3 => rw [h1] at hc; cases hc

/-- **Green increments, ordinary sweep.** From the inputs of the row sweep of the exact run: at two
survivors with unchanged planned signs the full inverse moves by `O(t^s)` plus the tail of the far
tiles. No difference estimate is among the hypotheses. -/
theorem sweep_green_change {K : RowConst} {R : RunConst} {M_ov Rd : ℕ} {H_in C_in : ℝ}
    (h : RunInputs sch ω d st0 K R M_ov Rd H_in C_in)
    (hq : ∀ i ∈ (sweepRunM sch ω d st0).st.activeSet, (sweepRunM sch ω d st0).mass i = P.q)
    (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' η)
    (hC : TrialsCommitted sch ω d st0)
    (hcons : ∀ i ∈ st0.activeSet, (st0.site i).kind = .coupled →
      (st0.site i).a ^ 2 + H.clock s = Replay.lambdaSq P.σ P.q H.m)
    (hsm : reportStep P H s * R.C_r ≤ 1) {i j : Torus3D H.L}
    (hi : i ∈ (sweepRunM sch ω d st0).st.activeSet)
    (hj : j ∈ (sweepRunM sch ω d st0).st.activeSet) (hτi : τ i = τ' i) (hτj : τ j = τ' j) :
    ‖(sweepEndM sch ω d st0).fullRes i j - st0.fullRes i j‖ ≤
      M_ov * incG K R (reportStep P H s) + 2 * KG K * runTau K M_ov Rd := by
  have hc : ∀ x, (st0.site x).kind = .coupled →
      (st0.site x).a ^ 2 + H.clock s = Replay.lambdaSq P.σ P.q H.m := fun x hx =>
    hcons x (by simp [GlobalStageState.activeSet, hx]) hx
  exact fullRes_change h hq hi hj reportStep_nonneg hsm
    (noFlip_of_sign hV hT hC hτi (hc i)) (noFlip_of_sign hV hT hC hτj (hc j))

end

end Anderson3D.Bdry
