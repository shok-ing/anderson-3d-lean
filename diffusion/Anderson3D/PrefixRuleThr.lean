import Anderson3D.PrefixRuleTrialAcc
import Anderson3D.PrefixCommitLaw

/-!
# The thresholds of a tile converge

The exponent of the threshold of a tile is `colorDefectExp - d_col`. It depends on the colour of the tile and on `d_col` only. The colour
of the tile at `w` is eventually `colZ c.b w`. So the exponent is eventually constant if `d_col` is one number for the whole family.
(Without this condition it may move: nothing else in the family fixes `d_col`.)

* `thr_exp` : the exponent;
* `thrOn_tile` : `ThrOn` for the first trial and for the retry, from the shape of the stage, the clocks and the number `d_col`;
* `TileIn.thrOn` : the same from the inputs of the study of one tile.
-/

namespace Anderson3D.PrefixCommit

open Set Filter Topology
open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapLoc Anderson3D.GapA.Sched
open Anderson3D.PrefixTree Anderson3D.PrefixLim Anderson3D.PrefixRule Anderson3D.AugSweep
open AndersonTools

noncomputable section

variable {X : Type*} {l : ℝ → Filter X} {C : Set ℝ} {P : ℝ → X → ScaleParams} {H : ∀ κ x, HorizonConfig (P κ x)}
  {I : ∀ κ x, SchedInp (P κ x) (H κ x)} {s : ∀ κ x, Fin (H κ x).m} {c : ShapeConst} {w : Fin 3 → ℤ} {A : ℝ → X → ℝ} {t₀ : ℝ → ℝ}

/-- **The exponent of the threshold is eventually one number.** -/
theorem thr_exp (hS : StageShape l C I s c) (hw : ∀ a, 0 ≤ w a) {d : ℝ} (hd : ∀ κ ∈ C, ∀ᶠ x in l κ, (P κ x).d_col = d) (aux : Bool)
    {κ : ℝ} (hκ : κ ∈ C) : ∀ᶠ x in l κ, (cfgF I s w aux κ x).rExp - (P κ x).d_col =
      Freedman.deltaPar / 2 + Freedman.etaPar / 4 - ((colZ c.b w).val : ℝ) * d - d := by
  filter_upwards [hS.tile hw ∅ hκ, hd κ hκ] with x h1 h2
  have h3 : ((I κ x).color (s κ x) (tileK (I κ x) (s κ x) w)).val = (colZ c.b w).val := congrArg Fin.val (h1 aux).colour
  change Freedman.deltaPar / 2 + Freedman.etaPar / 4 - (((I κ x).color (s κ x) (tileK (I κ x) (s κ x) w)).val : ℝ) * (P κ x).d_col -
    (P κ x).d_col = _
  rw [h3, h2]

/-- **The thresholds of a tile converge.** -/
theorem thrOn_tile (hS : StageShape l C I s c) (hw : ∀ a, 0 ≤ w a)
    (ht : ∀ κ ∈ C, 0 < t₀ κ ∧ Tendsto (fun x => (H κ x).clock (s κ x).val) (l κ) (𝓝 (t₀ κ)))
    (htt : TameOn l C fun κ x => (H κ x).clock (s κ x).val) {d : ℝ} (hd : ∀ κ ∈ C, ∀ᶠ x in l κ, (P κ x).d_col = d)
    (hA1 : ∀ κ ∈ C, ∀ᶠ x in l κ, 1 ≤ A κ x) (hA : TameOn l C A) (aux : Bool) : ThrOn l C (cfgF I s w aux) A t₀ where
  t := ht
  tt := htt
  e := (TameOn.const _).congr fun _ hκ => (thr_exp hS hw hd aux hκ).mono fun _ h => h.symm
  e1 := fun _ hκ => ⟨_, tendsto_const_nhds.congr' ((thr_exp hS hw hd aux hκ).mono fun _ h => h.symm)⟩
  A1 := hA1
  A := hA

/-- **The thresholds of the tile, from its inputs**, for the first trial and for the retry. -/
theorem TileIn.thrOn {r : ∀ κ x, Torus3D (H κ x).L → SRec} {E : ℝ → X → ℝ} {s₀ : ℕ}
    {ω : ∀ κ x, TileOmega (P κ x) (H κ x) (cfgF I s w false κ x)} (h : TileIn l C I s c w r A E s₀ t₀ ω) (hw : ∀ a, 0 ≤ w a)
    (hd : ∃ d, ∀ κ ∈ C, ∀ᶠ x in l κ, (P κ x).d_col = d) (aux : Bool) : ThrOn l C (cfgF I s w aux) A t₀ := by
  obtain ⟨d, hd⟩ := hd
  refine thrOn_tile h.shape hw (fun κ hκ => ⟨h.clock.pos κ hκ, h.clock.t κ hκ⟩) h.clock.pR.t hd (fun κ hκ => ?_) h.pass aux
  filter_upwards [h.entry aux κ hκ] with x hx
  obtain ⟨η, C1, u0, ρ, N, K, st, m, σ, -, h2⟩ := hx
  exact h2.gap.A1

end

end Anderson3D.PrefixCommit
