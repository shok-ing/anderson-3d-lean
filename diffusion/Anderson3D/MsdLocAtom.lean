import Anderson3D.MsdLocReads
import Anderson3D.GapASchedReads5

/-!
# What is constant on the atom of a tile

Moment proof, step 11, for the exact run at one energy. The atom of the tile at position `j` of the stage `s` is the set of
samples which agree with `ω` on all coordinates read before this tile.

* `state_atom`: the states at the boundaries up to `s`.
* `not_bad_same`, `not_bad_before`: the good trials before the tile, in the stage `s` and in earlier stages.
* **`alive_atom`**: so the event "nothing pending at these boundaries, and no bad trial before the tile" is a union of atoms.
-/

namespace Anderson3D.Msd

open scoped BigOperators
open Anderson3D.AugSweep
open Anderson3D Anderson3D.Operator Anderson3D.StageState Anderson3D.OrdinaryTile Anderson3D.GapA.Exec Anderson3D.GapA.Sched
open Anderson3D.Multiscale Anderson3D.OrdinaryTile.GapAPass Anderson3D.GapLoc Anderson3D.GapAL Anderson3D.GapAUniform
open Anderson3D.GapAProb Anderson3D.SweepReset Anderson3D.StageTrans
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} [Fintype PrivCoord] [DecidableEq PrivCoord]
  {PrivVal : PrivCoord → Type} [∀ c, Fintype (PrivVal c)] [∀ c, DecidableEq (PrivVal c)]
  {P_priv : Replay.FiniteProductSpace PrivCoord PrivVal} {I : SchedInp P H} {pSite : PrivCoord → Torus3D H.L}
  {F : SeedFam P_priv I pSite} {A_pass : ℝ} {signOf : GlobalStageState H.L → Torus3D H.L → Bool}
  {D : RunLoc fun s : Fin H.m => sched F A_pass signOf s} {u v : ℝ} {e1 e2 : ResetFun H}
  {S0 : GlobalStageState H.L} {E : ℝ}

/-- Good trials have good prefixes. -/
def GoodPre (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool)
    (D : RunLoc fun s : Fin H.m => sched F A_pass signOf s) (u v : ℝ) (e1 e2 : ResetFun H) (S0 : GlobalStageState H.L) (E : ℝ) (s : Fin H.m) :
    Prop :=
  ∀ j (hj : j < (sched F A_pass signOf s).order.length) ω, ω ∉ badAt F A_pass signOf s j hj (runAcc F A_pass signOf D u v e1 e2 S0 E s j) →
    let acc := runAcc F A_pass signOf D u v e1 e2 S0 E s j ω
    goodM ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]) acc.st acc.mass (signOf acc.st) A_pass
      ((sched F A_pass signOf s).cfg (sched F A_pass signOf s).order[j]).numSlots
      ((sched F A_pass signOf s).seed (sched F A_pass signOf s).order[j] ω)

variable (hD : RunLocOK D u v) (hE : E ∈ Set.Ioo u v) (hη : ∀ s ω, (D.clear s).η ω = fullOmegaTrueSign ω)
  (h0 : HasRec S0 (fun x => ⟨eraseExact (D.r0 E x), 1, false⟩))

include hD hE hη h0

omit hD hE hη h0 in
/-- The atom of a later stage lies in the atom of an earlier one. -/
lemma atom_before {s s' : Fin H.m} (hs : s'.val < s.val) (j : ℕ) {ω ω' : FullOmega H.L H.m PrivCoord PrivVal}
    (hω : ω' ∈ runAtom F A_pass signOf D u v e1 e2 S0 E s j ω) :
    ω' ∈ runAtom F A_pass signOf D u v e1 e2 S0 E s' (sched F A_pass signOf s').order.length ω := by
  have hω0 := histCyl_anti (sub_runHist F A_pass signOf s ω _ _ _ _) hω
  refine histCyl_anti ?_ hω0
  refine Finset.Subset.trans ?_ (stReads_mono ω (Nat.succ_le_of_lt hs))
  rw [Nat.succ_eq_add_one, stReads_succ ω s']
  exact Finset.subset_union_left

/-- **The states at the earlier boundaries.** -/
theorem state_atom {s : Fin H.m} {j : ℕ} {ω ω' : FullOmega H.L H.m PrivCoord PrivVal} (hg : ClearGood D u v E s ω)
    (hω : ω' ∈ runAtom F A_pass signOf D u v e1 e2 S0 E s j ω) {n : ℕ} (hn : n ≤ s.val) :
    exState D u v e1 e2 S0 E ω' n = exState D u v e1 e2 S0 E ω n := by
  have hω0 := histCyl_anti (sub_runHist F A_pass signOf s ω _ _ _ _) hω
  exact ((entryConst_run (e1 := e1) (e2 := e2) hD hE hη h0 n).same ω (fun s'' h => hg s'' (lt_of_lt_of_le h hn)) ω'
    (histCyl_anti (stReads_mono ω hn) hω0)).st

/-- **Good trials before the tile, in the same stage.** -/
theorem not_bad_same {s : Fin H.m} {j : ℕ} {ω ω' : FullOmega H.L H.m PrivCoord PrivVal}
    (hg : ClearGood D u v E s ω) (hω : ω' ∈ runAtom F A_pass signOf D u v e1 e2 S0 E s j ω)
    (hG : GoodPre F A_pass signOf D u v e1 e2 S0 E s) {i : ℕ} (hij : i < j) (hi : i < (sched F A_pass signOf s).order.length)
    (h : ω ∉ badAt F A_pass signOf s i hi (runAcc F A_pass signOf D u v e1 e2 S0 E s i)) :
    ω' ∉ badAt F A_pass signOf s i hi (runAcc F A_pass signOf D u v e1 e2 S0 E s i) := by
  have hsub : ω' ∈ runAtom F A_pass signOf D u v e1 e2 S0 E s i ω := by
    refine histCyl_anti ?_ hω
    exact Finset.union_subset_union_right (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_subset_range.2 hij.le))
  exact not_bad_congr (runAcc_const hD hE hη h0 s hi.le hg hsub) (hG i hi ω h) (histCyl_agree hω i hi hij) h

/-- **Good trials of the earlier stages.** -/
theorem not_bad_before {s s' : Fin H.m} (hs : s'.val < s.val) {j : ℕ} {ω ω' : FullOmega H.L H.m PrivCoord PrivVal}
    (hg : ClearGood D u v E s ω) (hω : ω' ∈ runAtom F A_pass signOf D u v e1 e2 S0 E s j ω)
    (hG : GoodPre F A_pass signOf D u v e1 e2 S0 E s') {i : ℕ} (hi : i < (sched F A_pass signOf s').order.length)
    (h : ω ∉ badAt F A_pass signOf s' i hi (runAcc F A_pass signOf D u v e1 e2 S0 E s' i)) :
    ω' ∉ badAt F A_pass signOf s' i hi (runAcc F A_pass signOf D u v e1 e2 S0 E s' i) :=
  not_bad_same hD hE hη h0 (fun s'' h' => hg s'' (h'.trans hs)) (atom_before hs j hω) hG hi hi h

/-- Alive before the tile at position `j` of the stage `s`: nothing pending at the boundaries from `j₀` to `s`, and no bad trial. -/
def AliveAt (F : SeedFam P_priv I pSite) (A_pass : ℝ) (signOf : GlobalStageState H.L → Torus3D H.L → Bool)
    (D : RunLoc fun s : Fin H.m => sched F A_pass signOf s) (u v : ℝ) (e1 e2 : ResetFun H) (S0 : GlobalStageState H.L) (E : ℝ) (j₀ : ℕ)
    (s : Fin H.m) (j : ℕ) (ω : FullOmega H.L H.m PrivCoord PrivVal) : Prop :=
  (∀ n, j₀ ≤ n → n ≤ s.val → (exState D u v e1 e2 S0 E ω n).pendingSet = ∅) ∧
  (∀ s' : Fin H.m, j₀ ≤ s'.val → s'.val < s.val → ∀ i hi,
    ω ∉ badAt F A_pass signOf s' i hi (runAcc F A_pass signOf D u v e1 e2 S0 E s' i)) ∧
  ∀ i hi, i < j → ω ∉ badAt F A_pass signOf s i hi (runAcc F A_pass signOf D u v e1 e2 S0 E s i)

/-- **Alive is a union of atoms.** -/
theorem alive_atom (j₀ : ℕ) {s : Fin H.m} {j : ℕ} {ω ω' : FullOmega H.L H.m PrivCoord PrivVal} (hg : ClearGood D u v E s ω) (hω : ω' ∈ runAtom F A_pass signOf D u v e1 e2 S0 E s j ω)
    (hG : ∀ s' : Fin H.m, j₀ ≤ s'.val → s'.val ≤ s.val → GoodPre F A_pass signOf D u v e1 e2 S0 E s') (hs : j₀ ≤ s.val) :
    AliveAt F A_pass signOf D u v e1 e2 S0 E j₀ s j ω' ↔ AliveAt F A_pass signOf D u v e1 e2 S0 E j₀ s j ω := by
  have key : ∀ {ω ω' : FullOmega H.L H.m PrivCoord PrivVal}, ClearGood D u v E s ω →
      ω' ∈ runAtom F A_pass signOf D u v e1 e2 S0 E s j ω → AliveAt F A_pass signOf D u v e1 e2 S0 E j₀ s j ω →
      AliveAt F A_pass signOf D u v e1 e2 S0 E j₀ s j ω' := by
    intro ω ω' hg hω h
    refine ⟨fun n h1 h2 => ?_, fun s' h1 h2 i hi => ?_, fun i hi hij => ?_⟩
    · rw [state_atom hD hE hη h0 hg hω h2]; exact h.1 n h1 h2
    · exact not_bad_before hD hE hη h0 h2 hg hω (hG s' h1 h2.le) hi (h.2.1 s' h1 h2 i hi)
    · exact not_bad_same hD hE hη h0 hg hω (hG s hs le_rfl) hij hi (h.2.2 i hi hij)
  refine ⟨key ?_ ?_, key hg hω⟩
  · exact (entryConst_run (e1 := e1) (e2 := e2) hD hE hη h0 s).good ω hg ω'
      (histCyl_anti (sub_runHist F A_pass signOf s ω _ _ _ _) hω)
  · rw [(runAtom_const hD hE hη h0 s hg hω).2]
    exact self_mem_histCyl _ _

end

end Anderson3D.Msd
