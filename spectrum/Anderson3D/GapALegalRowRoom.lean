import Anderson3D.GapALegalRowEnd

/-!
# Part A, O3: the fourth sum after the sweep, at the new clock, with fixed room

`H_i / (q t)^(1+δ) ≤ .75 q^(1-δ) + o(1)`, because `F = t |W|²` carries the clock
and all surviving ports end at mass `q`.
-/

namespace Anderson3D.GapALegal

open Anderson3D Anderson3D.StageState Anderson3D.SweepReset
open AndersonTools

noncomputable section

/-- Cap of the fourth sum after the sweep, relative to `(q t)^(1+δ)`: halfway between
`3/4 q^(1-δ)` and `3/4`. -/
def kappaSw (q : ℝ) : ℝ := 3 / 8 * (1 + q ^ (1 - Freedman.deltaPar))

lemma q_pow_lt_one {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : q ^ (1 - Freedman.deltaPar) < 1 :=
  Real.rpow_lt_one hq.le hq1 (by unfold Freedman.deltaPar; norm_num)

lemma kappaSw_lt {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : kappaSw q < 3 / 4 := by
  have := q_pow_lt_one hq hq1; unfold kappaSw; linarith

lemma kappaSw_pos {q : ℝ} (hq : 0 < q) : 0 < kappaSw q := by
  have := Real.rpow_pos_of_pos hq (1 - Freedman.deltaPar); unfold kappaSw; linarith

variable {L : ℕ} [NeZero L] {K : RowConst} {Sw : RowSweep K L} {st_in st_sw : GlobalStageState L}
  {q : ℝ}

/-- **Fourth sum of the post-sweep state at its own clock `q t`**, from the entering cap
`3/4 t^(1+δ)`, for ANY ratio `κ` above the endpoint `3/4 q^(1-δ)`: all increases (`δ` per tile) and
the tail together must be at most the room `κ - 3/4 q^(1-δ)` of `t^(1+δ)`. -/
theorem RowSweep.Ends.fourth_room_of (h : Sw.Ends st_in st_sw q) (hq : 0 < q) (hq1 : q < 1) {δ κ : ℝ}
    (hκ : 3 / 4 * q ^ (1 - Freedman.deltaPar) ≤ κ) (hδ : 0 ≤ δ)
    (hH : ∀ i, st_in.activeRowFourthSum i ≤ 3 / 4 * st_in.t ^ (1 + Freedman.deltaPar))
    (hloc : ∀ k < Sw.n, Sw.δH k ≤ δ)
    (hsmall : Sw.M_ov * δ + K.KH * Sw.tau ≤
      (κ - 3 / 4 * q ^ (1 - Freedman.deltaPar)) * K.t ^ (1 + Freedman.deltaPar))
    (i : {x // x ∈ st_sw.activeSet}) :
    st_sw.activeRowFourthSum i ≤ κ * st_sw.t ^ (1 + Freedman.deltaPar) := by
  have hi : i.1 ∈ (Sw.M Sw.n).act := by rw [h.act_out]; exact i.2
  have h1 := Sw.fourth_row hi
  have h2 := h.exit.fourth_eq h.t_sw_nn (κ := q) (by rw [Sw.t_all le_rfl]; exact h.t_sw) i
  have h3 := h.entry.fourth_eq (by rw [h.t_in]; exact K.ht.le) (κ := 1)
    (by rw [Sw.t_eq, h.t_in, one_mul]) ⟨i.1, h.act_in i.2⟩
  have h4 := hH ⟨i.1, h.act_in i.2⟩
  rw [h3, h.t_in] at h4
  have h5 := SweepCommit.sweep_scalar_accumulation (Sw.near i.1) Sw.δH (Sw.near_card i.1) hδ
    (fun k hk => hloc k (Finset.mem_range.1 (Finset.mem_filter.1 hk).1))
    (δ_conv := 0) (δ_tail := K.KH * Sw.tau) (by linarith : (Sw.M Sw.n).H4 i.1 ≤ _)
  set T := K.t ^ (1 + Freedman.deltaPar) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos K.ht _
  set Q := q ^ (1 - Freedman.deltaPar) with hQ
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hq _
  have hQ1 : Q < 1 := q_pow_lt_one hq hq1
  have hHn : (Sw.M Sw.n).H4 i.1 ≤ 3 / 4 * T + (κ - 3 / 4 * Q) * T := by linarith
  have hclock : q ^ 2 * T = Q * st_sw.t ^ (1 + Freedman.deltaPar) := by
    rw [h.t_sw, Real.mul_rpow hq.le K.ht.le, hT, hQ, ← mul_assoc, ← Real.rpow_add hq]
    norm_num
  have hS0 : 0 < st_sw.t ^ (1 + Freedman.deltaPar) :=
    Real.rpow_pos_of_pos (by rw [h.t_sw]; exact mul_pos hq K.ht) _
  rw [h2]
  have h6 := mul_le_mul_of_nonneg_left hHn (sq_nonneg q)
  have h7 : q ^ 2 * (3 / 4 * T + (κ - 3 / 4 * Q) * T) =
      (3 / 4 * Q + (κ - 3 / 4 * Q) * Q) * st_sw.t ^ (1 + Freedman.deltaPar) := by
    calc _ = (3 / 4 + (κ - 3 / 4 * Q)) * (q ^ 2 * T) := by ring
      _ = _ := by rw [hclock]; ring
  rw [h7] at h6
  refine h6.trans (mul_le_mul_of_nonneg_right ?_ hS0.le)
  nlinarith

/-- `fourth_room_of` at the ratio `kappaSw q`. -/
theorem RowSweep.Ends.fourth_room (h : Sw.Ends st_in st_sw q) (hq : 0 < q) (hq1 : q < 1) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hH : ∀ i, st_in.activeRowFourthSum i ≤ 3 / 4 * st_in.t ^ (1 + Freedman.deltaPar))
    (hloc : ∀ k < Sw.n, Sw.δH k ≤ δ)
    (hsmall : Sw.M_ov * δ + K.KH * Sw.tau ≤
      3 / 8 * (1 - q ^ (1 - Freedman.deltaPar)) * K.t ^ (1 + Freedman.deltaPar))
    (i : {x // x ∈ st_sw.activeSet}) :
    st_sw.activeRowFourthSum i ≤ kappaSw q * st_sw.t ^ (1 + Freedman.deltaPar) := by
  have h1 := q_pow_lt_one hq hq1
  refine h.fourth_room_of hq hq1 (by unfold kappaSw; linarith) hδ hH hloc ?_ i
  rw [show kappaSw q - 3 / 4 * q ^ (1 - Freedman.deltaPar) =
    3 / 8 * (1 - q ^ (1 - Freedman.deltaPar)) by unfold kappaSw; ring]
  exact hsmall

/-- The smallness condition of `fourth_room` for the outer allowance `2 t^(1+δ) t^(k/4)` of a tile
plus a preconversion error `ε`. -/
theorem fourth_room_small {t M_ov ε tail q : ℝ} (ht : 0 < t)
    (h1 : 2 * M_ov * t ^ (Freedman.kPar / 4) ≤ 3 / 16 * (1 - q ^ (1 - Freedman.deltaPar)))
    (h2 : M_ov * ε + tail ≤
      3 / 16 * (1 - q ^ (1 - Freedman.deltaPar)) * t ^ (1 + Freedman.deltaPar)) :
    M_ov * (2 * t ^ (1 + Freedman.deltaPar) * t ^ (Freedman.kPar / 4) + ε) + tail ≤
      3 / 8 * (1 - q ^ (1 - Freedman.deltaPar)) * t ^ (1 + Freedman.deltaPar) := by
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos ht (1 + Freedman.deltaPar)).le
  linarith

end

end Anderson3D.GapALegal
