import Anderson3D.BdryReport
import Anderson3D.GapAJoinRows
import Anderson3D.GapALegalFormExec

/-!
# Boundary values, step (11), part 5: the sweep increment is a power of the clock

* `reportStep_le_sqrt`: the change of a report without a flip is at most `t^(1/2)`, uniformly in the
  disorder and in the horizon.
* `tail_le`: the far tail of `sweep_green_change` is at most `2 t² / M_A`. This is `RowTails.tailU`,
  because `RowConst.KU = M_A * KG`.
* `sweep_green_rate`: the sweep moves the entry by at most `rateC K R * t^s`, with a constant
  `rateC` which contains no negative power of the clock.
-/

namespace Anderson3D.Bdry

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.OrdinaryTile
open Anderson3D.GapALegal Anderson3D.GapA.Exec Anderson3D.GapA.Sched Anderson3D.GapAJoin
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {s : ℕ}

theorem reportStep_le_sqrt : reportStep P H s ≤ Real.sqrt (H.clock s) := by
  have ht := H.clock_pos s
  have ha := reportMag_pos P H (n := s + 1) (by omega)
  have h0 := stage_reportMag_sq H (P := P) s
  have h1 := GapALegalForm.reportMag_sq P H s
  have hq0 := P.hq0; have hq1 := P.hq_lt1
  have h2 : (1 - P.q) * H.clock s ≤ Replay.reportMag P.σ P.q H.m (s + 1) ^ 2 := by
    nlinarith [sq_nonneg (Replay.reportMag P.σ P.q H.m s)]
  unfold reportStep
  rw [div_le_iff₀ ha]
  have hs := Real.sq_sqrt ht.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow (Real.sqrt (H.clock s)), hs]
  have h3 : 0 ≤ (1 - P.q) * H.clock s := mul_nonneg (by linarith) ht.le
  calc ((1 - P.q) * H.clock s) ^ 2 = ((1 - P.q) * H.clock s) * ((1 - P.q) * H.clock s) := sq _
    _ ≤ H.clock s * Replay.reportMag P.σ P.q H.m (s + 1) ^ 2 :=
        mul_le_mul (by nlinarith) h2 h3 ht.le

/-- The far tail in terms of the tail of the finished row sweep. -/
theorem tail_le {K : RowConst} {R : RunConst} {Rd : ℕ} (hT : RowTails K R Rd) (hM : 0 < K.M_A) :
    2 * KG K * runTau K 4096 Rd ≤ 2 / K.M_A * K.t ^ (2 : ℝ) := by
  have h : K.M_A * (KG K * runTau K 4096 Rd) ≤ K.t ^ (2 : ℝ) := by
    have := hT.tailU
    rwa [show K.KU = K.M_A * KG K from rfl, mul_assoc] at this
  have h' : KG K * runTau K 4096 Rd ≤ K.t ^ (2 : ℝ) / K.M_A := by
    rw [le_div_iff₀ hM]; linarith
  calc 2 * KG K * runTau K 4096 Rd = 2 * (KG K * runTau K 4096 Rd) := by ring
    _ ≤ 2 * (K.t ^ (2 : ℝ) / K.M_A) := by linarith
    _ = _ := by ring

/-- The constant of the sweep increment. -/
def rateC (K : RowConst) (R : RunConst) : ℝ :=
  4096 * ((2 + K.C_ρ * R.C_r) / R.m + 3 * R.C_r * max R.g (R.W₀ / R.m)) + 2 / K.M_A

theorem incG_le {K : RowConst} {R : RunConst} {ε : ℝ} (hε : ε ≤ K.t ^ Freedman.sPar) :
    incG K R ε ≤ ((2 + K.C_ρ * R.C_r) / R.m + 3 * R.C_r * max R.g (R.W₀ / R.m)) *
      K.t ^ Freedman.sPar := by
  have h2 := R.m_pos; have h3 := R.C_r_nn; have h4 := K.hCρ
  have h5 : 0 ≤ max R.g (R.W₀ / R.m) := le_max_of_le_right (div_nonneg R.W₀_nn h2.le)
  have h6 := mul_le_mul_of_nonneg_right hε h3
  have h7 := mul_le_mul_of_nonneg_left h6 h4
  have h8 := mul_le_mul_of_nonneg_right h6 h5
  have h9 : (2 * K.t ^ Freedman.sPar + K.C_ρ * (ε * R.C_r)) / R.m ≤
      (2 * K.t ^ Freedman.sPar + K.C_ρ * (K.t ^ Freedman.sPar * R.C_r)) / R.m :=
    div_le_div_of_nonneg_right (by linarith) h2.le
  calc incG K R ε ≤ (2 * K.t ^ Freedman.sPar + K.C_ρ * (K.t ^ Freedman.sPar * R.C_r)) / R.m +
        3 * (K.t ^ Freedman.sPar * R.C_r * max R.g (R.W₀ / R.m)) := by unfold incG; linarith
    _ = _ := by ring

variable {Ω : Type} {sch : SweepSchedule P H Ω s} {ω : Ω} {d : ∀ k, TileDecision sch k}
  {st0 : GlobalStageState H.L} {τ τ' η : Torus3D H.L → Bool}

/-- **Green increments, ordinary sweep, with rate.** `RunInputs` and `RowTails` are the two
packages which the finished proof supplies for its run (`rows_sched`, `exists_rows_stored`). -/
theorem sweep_green_rate {K : RowConst} {R : RunConst} {Rd : ℕ} {H_in C_in : ℝ}
    (h : RunInputs sch ω d st0 K R 4096 Rd H_in C_in) (hR : RowTails K R Rd) (hM : 0 < K.M_A)
    (hq : ∀ i ∈ (sweepRunM sch ω d st0).st.activeSet, (sweepRunM sch ω d st0).mass i = P.q)
    (hV : SweepScheduleValid sch) (hT : SweepTruth sch ω st0 τ τ' η)
    (hC : TrialsCommitted sch ω d st0)
    (hcons : ∀ i ∈ st0.activeSet, (st0.site i).kind = .coupled →
      (st0.site i).a ^ 2 + H.clock s = Replay.lambdaSq P.σ P.q H.m)
    (hsm : Real.sqrt (H.clock s) * R.C_r ≤ 1) {i j : Torus3D H.L}
    (hi : i ∈ (sweepRunM sch ω d st0).st.activeSet)
    (hj : j ∈ (sweepRunM sch ω d st0).st.activeSet) (hτi : τ i = τ' i) (hτj : τ j = τ' j) :
    ‖(sweepEndM sch ω d st0).fullRes i j - st0.fullRes i j‖ ≤
      rateC K R * H.clock s ^ Freedman.sPar := by
  have ht := H.clock_pos s
  have ht1 := H.clock_le_one s
  have hcl := h.clock
  have hs1 : Freedman.sPar ≤ 1 / 2 := by norm_num [Freedman.sPar]
  have hstep : reportStep P H s ≤ K.t ^ Freedman.sPar := by
    rw [← hcl]
    refine reportStep_le_sqrt.trans ?_
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1 hs1
  have h2 : K.t ^ (2 : ℝ) ≤ K.t ^ Freedman.sPar := by
    rw [← hcl]; exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  have hm := sweep_green_change h hq hV hT hC hcons
    ((mul_le_mul_of_nonneg_right reportStep_le_sqrt R.C_r_nn).trans hsm) hi hj hτi hτj
  have h3 := incG_le (K := K) (R := R) hstep
  have h4 := (tail_le hR hM).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [hcl]
  unfold rateC
  push_cast at hm
  nlinarith

end

end Anderson3D.Bdry
