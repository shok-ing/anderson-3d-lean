import Anderson3D.GapACondBridge

/-!
# Part A: history cylinders have positive probability

Every flip value has positive probability at every index, so a cylinder that fixes only flip
coordinates has positive probability. This discharges `hpos` of `tile_fail_piece_prob_le`.
-/

namespace Anderson3D.OrdinaryTile.GapACond

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile
open AndersonTools

noncomputable section

lemma flipStepWeight_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) (b : Bool) :
    0 < Replay.flipStepWeight q n b := by
  have h1 : q ^ (n + 1) < q ^ n := pow_lt_pow_right_of_lt_one₀ hq0 hq1 (Nat.lt_succ_self n)
  have h2 : q ^ n ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hd : 0 < 1 - q ^ (n + 1) := by linarith
  have h3 : (1 - q ^ n) / (1 - q ^ (n + 1)) < 1 := by rw [div_lt_one hd]; linarith
  have h4 : Real.sqrt ((1 - q ^ n) / (1 - q ^ (n + 1))) < 1 := by
    have h := Real.sqrt_lt_sqrt (div_nonneg (by linarith) hd.le) h3
    rwa [Real.sqrt_one] at h
  have h5 := Real.sqrt_nonneg ((1 - q ^ n) / (1 - q ^ (n + 1)))
  cases b <;> simp only [Replay.flipStepWeight, Replay.flipProb, Bool.false_eq_true, ↓reduceIte] <;>
    linarith

variable {P : ScaleParams} {H : HorizonConfig P} {s l : ℕ}

/-- A history without slot coordinates has positive probability under the tile law. -/
theorem histCylinder_pos (T : TileConfig P H s l)
    (R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))) (v : TileOmega P H T)
    (hslot : ∀ k, TileCoord.slot k ∉ R0) :
    0 < (Anderson3D.OrdinaryTile.tileP T).eventProb
      (Replay.FiniteProductSpace.cylinder R0 v) := by
  refine GapAProb.eventProb_cylinder_pos _ R0 v fun c hc => ?_
  cases c with
  | slot k => exact absurd hc (hslot k)
  | phys x r => exact flipStepWeight_pos P.hq0 P.hq_lt1 (s + r.val) _

/-- `hpos` from `HistOK`. -/
theorem HistOK.cylinder_pos {T : TileConfig P H s l} {st0 : GlobalStageState H.L}
    {R0 : Finset (TileCoord H.L T.numSlots T.U_phys (H.m - s))} {v : TileOmega P H T}
    (h : HistOK T st0 R0 v) :
    0 < (Anderson3D.OrdinaryTile.tileP T).eventProb (Replay.FiniteProductSpace.cylinder R0 v) :=
  histCylinder_pos T R0 v h.slot

end

end Anderson3D.OrdinaryTile.GapACond
