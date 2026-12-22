import Anderson3D.GapALegalRowConst
import Anderson3D.GapALegalRowRoom
import Anderson3D.GapAReset2ExecM

/-!
# The rows at the sweep end: `SweepLag`, the fourth sum and the spatial decay

From `RunInputs` (the row sweep of the real execution) and the scalar conditions `RowClock` at the
entering clock. The conversion errors and the tails enter through the bounds that `RowSmall` proves
(`rowTails_of_rowSmall`). `exists_rowClock`: `RowClock` holds below one clock that depends only on
`q`, the number of colours and the colour exponent.
-/

namespace Anderson3D.GapAJoin

open scoped BigOperators Topology
open Anderson3D Anderson3D.StageState Anderson3D.SweepReset Anderson3D.GapALegal
open Anderson3D.GapAReset2 Anderson3D.GapA.Exec Filter
open AndersonTools

noncomputable section

/-- Scalar smallness at the entering clock `t`. -/
structure RowClock (P : ScaleParams) (t : ℝ) : Prop where
  colour : t ^ P.d_col ≤ 1 / 5
  lag : 4097 * t ^ (1 / 2 : ℝ) ≤ t ^ lagExp
  defect : ((P.Nc : ℝ) + 1) * t ^ (1 / 2 : ℝ) ≤ 1 / 4 * t ^ defectEndExp P
  fourth : 8192 * t ^ (Freedman.kPar / 4) ≤ 3 / 16 * (1 - P.q ^ (1 - Freedman.deltaPar))
  fourth' : 4097 * t ^ (2 : ℝ) ≤
    3 / 16 * (1 - P.q ^ (1 - Freedman.deltaPar)) * t ^ (1 + Freedman.deltaPar)

/-- Conversion errors and tails of the row constants. -/
structure RowTails (K : RowConst) (R : RunConst) (Rd : ℕ) : Prop where
  convU : R.convErrU K ≤ K.t ^ (1 / 2 : ℝ)
  convH : R.convErrH ≤ K.t ^ (2 : ℝ)
  convS : R.convErrS K ≤ K.t ^ (1 / 2 : ℝ)
  convW : R.convErrW ≤ K.t ^ (2 : ℝ)
  tailU : K.KU * runTau K 4096 Rd ≤ K.t ^ (2 : ℝ)
  tailH : K.KH * runTau K 4096 Rd ≤ K.t ^ (2 : ℝ)
  tailS : K.KS * runTau K 4096 Rd ≤ K.t ^ (2 : ℝ)
  tailW : 2 * K.KW * runTau K 4096 Rd ≤ K.t ^ (2 : ℝ)

/-- `RowTails` from the smallness of the explicit row constants. -/
theorem rowTails_of_rowSmall {p : RowPar} {CH Cin : ℝ} {hCH : 0 ≤ CH} {hCin : 0 ≤ Cin} {t : Clk}
    (h : RowSmall p hCH hCin t) : RowTails (rowK p t) (rowR p hCH hCin t) (rowRd t) := by
  obtain ⟨-, h1, h2, h3, h4⟩ := h.tail _ (Or.inl rfl)
  exact ⟨h.convU, h.convH, h.convS, h.convW, h1, h2, h3, h4⟩

/-- Constant of the lag at the sweep end. -/
def joinΛ : ℝ := 2 * ((4096 : ℕ) : ℝ) + 1

lemma joinΛ_nn : 0 ≤ joinΛ := by unfold joinΛ; positivity

/-- Error of the spatial constant at the sweep end. -/
def rowErr (t : ℝ) : ℝ := 12290 * t ^ lagExp

section Run

variable {P : ScaleParams} {H : HorizonConfig P} {Ω : Type} {s : ℕ} {sch : SweepSchedule P H Ω s}
  {ω : Ω} {d : ∀ k, TileDecision sch k} {st0 : GlobalStageState H.L} {K : RowConst} {R : RunConst}
  {Rd : ℕ} {H_in C_in : ℝ}

/-- **The three row statements at the sweep end.** -/
theorem rows_sweepEnd (h : RunInputs sch ω d st0 K R 4096 Rd H_in C_in)
    (hq : ∀ i ∈ (sweepRunM sch ω d st0).st.activeSet, (sweepRunM sch ω d st0).mass i = P.q)
    (hT : RowTails K R Rd) (hc : RowClock P K.t) (ht1 : K.t ≤ 1)
    (hdisj : ∀ k < sch.order.length, ∀ k' < sch.order.length, k ≠ k' → runCol sch k = runCol sch k' →
      Disjoint (runTest sch d k) (runTest sch d k'))
    (hH : ∀ i, st0.activeRowFourthSum i ≤ 3 / 4 * st0.t ^ (1 + Freedman.deltaPar)) {C : ℝ}
    (hW : ∀ i ∈ st0.activeSet, ∀ j ∈ st0.activeSet, i ≠ j → st0.activeOffDiagWnorm i j ≤
      C * (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar))
    {C_ρ₀ : ℝ} (hCρ : K.C_ρ ≤ C_ρ₀) :
    SweepLag H s (sweepEndM sch ω d st0) joinΛ K.C_ρ joinΛ C_ρ₀ ∧
      (∀ i, (sweepEndM sch ω d st0).activeRowFourthSum i ≤
        kappaSw P.q * (sweepEndM sch ω d st0).t ^ (1 + Freedman.deltaPar)) ∧
      ∀ i ∈ (sweepEndM sch ω d st0).activeSet, ∀ j ∈ (sweepEndM sch ω d st0).activeSet, i ≠ j →
        (sweepEndM sch ω d st0).activeOffDiagWnorm i j ≤ (C + rowErr (H.clock s)) *
          (1 + (ResetGeom.torusLinfDist H.L i j : ℝ)) ^ (-Freedman.betaPar) := by
  have hE := h.sweep_ends hq
  have hKt := h.clock
  have ht := K.ht
  have hKC := K.hCρ
  have hh : 0 < K.t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
  have h2 : 0 < K.t ^ (2 : ℝ) := Real.rpow_pos_of_pos ht _
  have hl : 0 < K.t ^ lagExp := Real.rpow_pos_of_pos ht _
  have h2h : K.t ^ (2 : ℝ) ≤ K.t ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
  have hhl : K.t ^ (1 / 2 : ℝ) ≤ K.t ^ lagExp := by linarith [hc.lag]
  have hcast : ((4096 : ℕ) : ℝ) = 4096 := by norm_num
  have hNc : (P.Nc : ℝ) * K.t ^ (1 / 2 : ℝ) + K.t ^ (2 : ℝ) ≤ 1 / 4 * K.t ^ defectEndExp P := by
    linarith [hc.defect]
  have hNc0 : (0 : ℝ) ≤ P.Nc := Nat.cast_nonneg _
  have hlag : ∀ i ∈ (sweepEndM sch ω d st0).activeSet,
      ‖(sweepEndM sch ω d st0).siteU i‖ ≤ joinΛ * K.t ^ lagExp :=
    hE.lag_pow hh.le h.reset (fun k _ => add_le_add le_rfl hT.convU) (by
      change ((4096 : ℕ) : ℝ) * K.t ^ (1 / 2 : ℝ) + K.KU * runTau K 4096 Rd ≤ _
      rw [hcast]; linarith [hc.lag, hT.tailU])
  have hbp := hE.bPlus_pow P hc.colour h.reset (runCol sch)
    (fun k hk => by
      have hk' : k < sch.order.length := hk
      unfold runCol; rw [dite_eq_left hk']; exact Fin.is_lt _)
    hh.le hdisj (fun k _ => add_le_add le_rfl hT.convS)
    (by
      change (P.Nc : ℝ) * K.t ^ (1 / 2 : ℝ) + K.KS * runTau K 4096 Rd ≤ _
      linarith [hT.tailS])
    (mul_nonneg joinΛ_nn hl.le) hlag
  refine ⟨⟨joinΛ_nn, le_rfl, hKC, hCρ, by rw [hKt]; exact hlag, ?_⟩, ?_, ?_⟩
  · unfold lagBPlus; rw [hKt]; exact hbp
  · refine hE.fourth_room P.hq0 P.hq_lt1
      (δ := 2 * K.t ^ (1 + Freedman.deltaPar) * K.t ^ (Freedman.kPar / 4) + K.t ^ (2 : ℝ))
      (by positivity) hH (fun k _ => add_le_add le_rfl hT.convH) ?_
    change ((4096 : ℕ) : ℝ) * _ + K.KH * runTau K 4096 Rd ≤ _
    refine fourth_room_small ht (by rw [hcast]; linarith [hc.fourth]) ?_
    rw [hcast]; linarith [hc.fourth', hT.tailH]
  · intro i hi j hj hij
    refine (hE.hsp_pre (δ := 2 * K.t ^ lagExp + K.t ^ (2 : ℝ)) (by positivity) hW
      (fun k _ => add_le_add le_rfl hT.convW) i hi j hj hij).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _))
    change C + ((4096 : ℕ) : ℝ) * _ + 0 + 2 * K.KW * runTau K 4096 Rd ≤ _
    rw [hcast, hKt]; unfold rowErr
    linarith [hT.tailW, hc.lag]

end Run

/-! ## The clock threshold -/

/-- **`RowClock` below one clock.** -/
theorem exists_rowClock (q d : ℝ) (Nc : ℕ) (hq0 : 0 < q) (hq1 : q < 1) (hd : 0 < d) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (P : ScaleParams) (t : ℝ), P.q = q → P.d_col = d → P.Nc = Nc → 0 < t →
      t ≤ t₀ → RowClock P t := by
  have hQ : 0 < 1 - q ^ (1 - Freedman.deltaPar) := sub_pos.2 (q_pow_lt_one hq0 hq1)
  have hs : (0 : ℝ) < 1 / 2 - lagExp := by unfold lagExp Freedman.sPar; norm_num
  have hk : (0 : ℝ) < Freedman.kPar / 4 := by
    unfold Freedman.kPar Freedman.aStarPar Freedman.sPar; norm_num
  have hD : (0 : ℝ) < 1 / 2 - (Freedman.deltaPar / 2 + Freedman.etaPar / 4) := by
    unfold Freedman.deltaPar Freedman.etaPar; norm_num
  have hd2 : (0 : ℝ) < 2 - (1 + Freedman.deltaPar) := by unfold Freedman.deltaPar; norm_num
  have hN : (0 : ℝ) < (Nc : ℝ) + 1 := by positivity
  have key : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ 1 ∧ t ^ d ≤ 1 / 5 ∧ t ^ (1 / 2 - lagExp) ≤ 1 / 4097 ∧
      t ^ (1 / 2 - (Freedman.deltaPar / 2 + Freedman.etaPar / 4)) ≤ 1 / (4 * ((Nc : ℝ) + 1)) ∧
      t ^ (Freedman.kPar / 4) ≤ 3 / 16 * (1 - q ^ (1 - Freedman.deltaPar)) / 8192 ∧
      t ^ (2 - (1 + Freedman.deltaPar)) ≤ 3 / 16 * (1 - q ^ (1 - Freedman.deltaPar)) / 4097 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ), clk_pow_small hd (ε := 1 / 5) (by norm_num),
      clk_pow_small hs (ε := 1 / 4097) (by norm_num),
      clk_pow_small hD (ε := 1 / (4 * ((Nc : ℝ) + 1))) (by positivity),
      clk_pow_small hk (ε := 3 / 16 * (1 - q ^ (1 - Freedman.deltaPar)) / 8192) (by positivity),
      clk_pow_small hd2 (ε := 3 / 16 * (1 - q ^ (1 - Freedman.deltaPar)) / 4097) (by positivity)]
      with t h0 h1 h2 h3 h4 h5
    exact ⟨h0.1, h0.2.le, h1, h2, h3, h4, h5⟩
  obtain ⟨t₁, ht₁, h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 key
  refine ⟨t₁ / 2, half_pos ht₁, fun P t hPq hPd hPN ht htt => ?_⟩
  obtain ⟨-, ht1, h1, h2, h3, h4, h5⟩ := h ⟨ht, lt_of_le_of_lt htt (half_lt_self ht₁)⟩
  have split : ∀ x y : ℝ, t ^ x = t ^ (x - y) * t ^ y := fun x y => by
    rw [← Real.rpow_add ht]; congr 1; ring
  refine ⟨by rw [hPd]; exact h1, ?_, ?_, by rw [hPq]; linarith, ?_⟩
  · have hp : 0 < t ^ lagExp := Real.rpow_pos_of_pos ht _
    rw [split (1 / 2) lagExp]
    have := mul_le_mul_of_nonneg_right h2 hp.le
    linarith
  · have hle : t ^ (Freedman.deltaPar / 2 + Freedman.etaPar / 4) ≤ t ^ defectEndExp P := by
      refine Real.rpow_le_rpow_of_exponent_ge ht ht1 ?_
      have h6 := mul_nonneg (Nat.cast_nonneg (α := ℝ) P.Nc) P.hd_col_pos.le
      unfold defectEndExp colorDefectExp; linarith
    have hp := Real.rpow_pos_of_pos ht (Freedman.deltaPar / 2 + Freedman.etaPar / 4)
    rw [hPN]
    calc ((Nc : ℝ) + 1) * t ^ (1 / 2 : ℝ) = ((Nc : ℝ) + 1) *
          t ^ (1 / 2 - (Freedman.deltaPar / 2 + Freedman.etaPar / 4)) *
            t ^ (Freedman.deltaPar / 2 + Freedman.etaPar / 4) := by
          rw [split (1 / 2) (Freedman.deltaPar / 2 + Freedman.etaPar / 4)]; ring
      _ ≤ 1 / 4 * t ^ (Freedman.deltaPar / 2 + Freedman.etaPar / 4) := by
          refine mul_le_mul_of_nonneg_right ?_ hp.le
          rw [le_div_iff₀ (by positivity)] at h3
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (by norm_num)
  · have hp : 0 < t ^ (1 + Freedman.deltaPar) := Real.rpow_pos_of_pos ht _
    rw [hPq, split 2 (1 + Freedman.deltaPar)]
    have := mul_le_mul_of_nonneg_right h5 hp.le
    linarith

end

end Anderson3D.GapAJoin
