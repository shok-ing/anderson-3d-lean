import Anderson3D.GapASchedSweep
import Anderson3D.GapALegalRowTile

/-!
# Part A, concrete schedule 5: the edits of the actual run along the processing order

`GapALegal.preconv_union_edit_sub_K0` puts the edits of one trial in `K_0`. Here: along the order of the
concrete schedule the edits of the committed trial at position `j` lie in `ordEdit`
(`runEdits_sub_ordEdit`), so `RowSweep.sep` holds for the actual run (`sched_run_sep`).
-/

namespace Anderson3D.GapA.Sched

open Anderson3D Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.Multiscale
open Anderson3D.GapAProb Anderson3D.GapA.Exec
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P}

section Sweep

variable {Ω : Type} {s : ℕ} (sch : SweepSchedule P H Ω s) (ω : Ω)

/-- Preconverted and edited sites of the committed trial of one tile step (`∅` if none). -/
def stepEdits (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT) (d : TileDecision sch k) :
    Finset (Torus3D H.L) :=
  if d.accept then (sch.cfg k).preconvSet acc.st ∪ (mainEndM sch ω acc k).editedSet
  else
    match d.retry with
    | some ω' => (sch.retryCfg k).preconvSet (rollbackM sch acc k) ∪ (retryEndM sch acc k ω').editedSet
    | none => ∅

theorem stepEdits_sub (acc : SweepAccM H.L sch.nT) (k : Fin sch.nT) (d : TileDecision sch k) :
    stepEdits sch ω acc k d ⊆ if d.accept then (sch.cfg k).K_0 else (sch.retryCfg k).K_0 := by
  unfold stepEdits
  split_ifs
  · exact GapALegal.preconv_union_edit_sub_K0 _ _ _ _ _ _ _
  · cases d.retry with
    | none => exact Finset.empty_subset _
    | some ω' => exact GapALegal.preconv_union_edit_sub_K0 _ _ _ _ _ _ _

end Sweep

section Concrete

variable {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal}
  {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool)
  (s : Fin H.m) (ω : FullOmega H.L H.m PrivCoord PrivVal)
  (d : ∀ k, TileDecision (sched F A_pass signOf s) k) (st0 : GlobalStageState H.L)

/-- Which configuration is run last at position `j`: the retry after a rejection. -/
def runAux (j : ℕ) : Bool :=
  if h : j < (sched F A_pass signOf s).order.length then
    !(d (sched F A_pass signOf s).order[j]).accept else false

/-- Edits of the run at position `j`. -/
def runEdits (j : ℕ) : Finset (Torus3D H.L) :=
  if h : j < (sched F A_pass signOf s).order.length then
    stepEdits (sched F A_pass signOf s) ω (prefixAccM (sched F A_pass signOf s) ω d st0 j)
      (sched F A_pass signOf s).order[j] (d (sched F A_pass signOf s).order[j]) else ∅

/-- **On the actual run the edits at position `j` lie in the cascade range `ordEdit`.** -/
theorem runEdits_sub_ordEdit (j : ℕ) : runEdits F A_pass signOf s ω d st0 j ⊆
    ordEdit I s (runAux F A_pass signOf s d) j := by
  by_cases h : j < (sched F A_pass signOf s).order.length
  · rw [runEdits, dite_eq_left h]
    refine (stepEdits_sub (sched F A_pass signOf s) ω _ _ _).trans ?_
    rw [ordEdit, dite_eq_left (show j < (colourOrder (I.color s)).length from h)]
    split_ifs <;> exact Finset.Subset.refl _
  · rw [runEdits, dite_eq_right h]; exact Finset.empty_subset _

/-- **`RowSweep.sep` for the edits of the actual run**, `R = ⌈t^-5⌉`. -/
theorem sched_run_sep : ∀ j < (sched F A_pass signOf s).order.length, ∀ i,
    i ∉ ordTest I s (runAux F A_pass signOf s d) j → ∀ a ∈ runEdits F A_pass signOf s ω d st0 j,
      Nat.ceil ((H.clock s.val) ^ (-5 : ℝ)) ≤ ResetGeom.torusL1Dist H.L i a :=
  fun j hj i hi a ha =>
    sched_order_sep I s _ j hj i hi a (runEdits_sub_ordEdit F A_pass signOf s ω d st0 j ha)

end Concrete

end

end Anderson3D.GapA.Sched
