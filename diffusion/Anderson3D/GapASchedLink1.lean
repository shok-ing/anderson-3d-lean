import Anderson3D.GapASchedReads6
import Anderson3D.GapLocClear
import Anderson3D.GapCGlueClear

/-!
# Part A, link 1: the clearing decisions of a sweep output are those of the stored run

`pre` is the output of the sweep and first reset of one stage, `Cn`, `r` are the node cuts and stored
records after it, and `pre.nextState E` carries the records `r E` off its cuts.  The node cuts of an
anchor are those of the sites in its ball (`nodeOf`).

* `recConst_of_rec`: `RecConst`.
* `ancCuts_sub_clrCuts`: an energy off `clrCuts` is off the cuts of the stored clearing step.
* `ancDec_eq_clrDec`: the decision of the stored clearing step at `E` is `clrDec` at `E`.
* `clearV_eq_clrV`, `clearF_eq_clrF`: installed and failed sets.
-/

namespace Anderson3D.GapA.Sched

open Set
open Anderson3D Anderson3D.StageState Anderson3D.StageTrans Anderson3D.Multiscale
open Anderson3D.GapLoc Anderson3D.GapBIn Anderson3D.GapCGlue
open AndersonTools

noncomputable section

variable {P : ScaleParams} {H : HorizonConfig P} {PrivCoord : Type} {PrivVal : PrivCoord → Type}

/-- Node cuts of the clearing anchor `y`: the cuts of the sites in its ball. -/
def nodeOf (s : Fin H.m) (Cn : Torus3D H.L → Finset ℝ) (y : Torus3D H.L) : Finset ℝ :=
  (recBall H s y).biUnion Cn

/-- An exact state carrying stored records has the stored heat records. -/
lemma recFull_of_hasRec {st : GlobalStageState H.L} {r : Torus3D H.L → SRec} (h : HasRec st r) :
    recFull st = fun x => toSiteRec (r x) := by
  funext x
  obtain ⟨h1, h2, _, h4, h5, _⟩ := eraseExact_eq_iff.mp (h x)
  unfold recFull toSiteRec
  rw [h1, h2, h4, h5]

section One

variable {ω : FullOmega H.L H.m PrivCoord PrivVal} {s : Fin H.m}
  {pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val}
  {Cn : Torus3D H.L → Finset ℝ} {r : ℝ → Torus3D H.L → SRec} (hC : NodeConst Cn r)
  (hrec : ∀ E ∈ Ioo P.u P.v, E ∉ pre.stageCuts → HasRec (pre.nextState E) (r E))

include hC hrec

/-- **`RecConst`.** -/
theorem recConst_of_rec : RecConst pre (nodeOf s Cn) := by
  intro y lo hi hcell E hE hF E' hE' hF' x hx
  have h1 := congrFun (recFull_of_hasRec (hrec E (hcell.sub hE) hF)) x
  have h2 := congrFun (recFull_of_hasRec (hrec E' (hcell.sub hE') hF')) x
  have h3 : r E x = r E' x :=
    hC x E E' (sameCell_biUnion.mp (GapCGlue.sameCell_of_isCell hcell hE hE') x hx)
  rw [h3, ← h2] at h1
  unfold recFull at h1
  injection h1 with a1 a2 a3 a4
  exact ⟨a1, a2, a3, a4⟩

/-- The cuts of the decision at `E` are among `clrCuts`. -/
lemma decCuts_sub_clrCuts (B0 : ℕ) {y : Torus3D H.L} {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hn : E ∉ nodeOf s Cn y) :
    decCuts P H B0 s y ω (fun x => toSiteRec (r E x)) (cellOf (nodeOf s Cn y) E) ⊆
      clrCuts pre (nodeOf s Cn) B0 := by
  obtain ⟨hcell, hEc⟩ := cell_of_sameCell hE hn
  set lo := kLo P {x | Replay.sameCell (nodeOf s Cn y) E x}
  set hi := kHi P {x | Replay.sameCell (nodeOf s Cn y) E x}
  obtain ⟨h1, h2⟩ : inRep pre (nodeOf s Cn) y lo ∈ Ioo lo hi ∧
      inRep pre (nodeOf s Cn) y lo ∉ pre.stageCuts := by
    have h := repEnergy_spec pre.stageCuts hcell.bounds.2.1
    unfold inRep; rw [← hcell.2]; exact h
  have hs := GapCGlue.sameCell_of_isCell hcell hEc h1
  have h3 : decCuts P H B0 s y ω (fun x => toSiteRec (r E x)) (cellOf (nodeOf s Cn y) E) =
      decCuts P H B0 s y ω (recFull (pre.nextState (inRep pre (nodeOf s Cn) y lo)))
        {e | Replay.sameCell (nodeOf s Cn y) (inRep pre (nodeOf s Cn) y lo) e} := by
    rw [recFull_of_hasRec (hrec _ (hcell.sub h1) h2), cellOf_eq_of_sameCell hs]
    exact decCuts_rec fun x hx => congrArg toSiteRec (hC x _ _ (sameCell_biUnion.mp hs x hx))
  rw [h3]
  exact fun c hc => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _,
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨lo, hcell.1, hc⟩)⟩)

/-- **An energy off `clrCuts` is off the cuts of the stored clearing step.** -/
theorem ancCuts_off_clrCuts (B0 : ℕ) (C0 : ℝ) {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hU : E ∉ clrCuts pre (nodeOf s Cn) B0) (y : Torus3D H.L) :
    E ∉ ancCuts (clearLayer (clearLoc P H PrivCoord PrivVal B0 C0 s)) ω Cn r y := by
  classical
  have hn : E ∉ nodeOf s Cn y := fun h => hU (node_sub_clrCuts y h)
  intro hm
  rcases Finset.mem_union.mp hm with h | h
  · exact hn h
  · obtain ⟨e0, _, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    have h2 : Replay.sameCell (nodeOf s Cn y) e0 E := h2
    have h1 : E ∈ decCuts P H B0 s y ω (fun x => toSiteRec (r e0 x)) (cellOf (nodeOf s Cn y) e0) := h1
    rw [cellOf_eq_of_sameCell h2, decCuts_rec (R' := fun x => toSiteRec (r E x)) fun x hx =>
      congrArg toSiteRec (hC x _ _ (sameCell_biUnion.mp h2 x hx))] at h1
    exact hU (decCuts_sub_clrCuts hC hrec B0 hE hn h1)

variable [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)]

/-- **The decision of the stored clearing step at `E`.** -/
theorem ancDec_eq_clrDec (B0 : ℕ) (C0 : ℝ) {E : ℝ} (hE : E ∈ Ioo P.u P.v)
    (hU : E ∉ clrCuts pre (nodeOf s Cn) B0) (y : Torus3D H.L) :
    ancDec (clearLayer (clearLoc P H PrivCoord PrivVal B0 C0 s)) P.u P.v ω Cn r E y =
      ((clrDec pre (nodeOf s Cn) B0 C0 E y).V, (clrDec pre (nodeOf s Cn) B0 C0 E y).F) := by
  have hL := clearLayer_reads (clearLocOK (P := P) (H := H) (PrivCoord := PrivCoord) (PrivVal := PrivVal)
    B0 C0 s)
  have hcut := ancCuts_off_clrCuts hC hrec B0 C0 hE hU y
  obtain ⟨h1, h2, h3⟩ := ancRep_spec (L := clearLayer (clearLoc P H PrivCoord PrivVal B0 C0 s)) (ω := ω)
    (C := Cn) (r := r) (c := y) hE hcut
  set e := ancRep (clearLayer (clearLoc P H PrivCoord PrivVal B0 C0 s)) P.u P.v ω Cn r E y with he
  obtain ⟨h4, h5⟩ := (sameCell_ancCuts hL hC y E e).mp h1
  have h4 : Replay.sameCell (nodeOf s Cn y) E e := h4
  have hn : E ∉ nodeOf s Cn y := fun h => hU (node_sub_clrCuts y h)
  have hn' : e ∉ nodeOf s Cn y := fun h => h3 (sub_ancCuts _ _ _ _ h)
  have h6 : e ∉ decCuts P H B0 s y ω (fun x => toSiteRec (r E x)) (cellOf (nodeOf s Cn y) E) :=
    notMem_sub_of_ancCuts hL hC h3 h4
  have h7 : E ∉ decCuts P H B0 s y ω (fun x => toSiteRec (r E x)) (cellOf (nodeOf s Cn y) E) := fun h =>
    hU (decCuts_sub_clrCuts hC hrec B0 hE hn h)
  have hEc := (cell_of_sameCell hE hn).2
  have hec := (cell_of_sameCell h2 hn').2
  rw [← cellSet_congr h4] at hec
  have key := decAt_rep (C := C0) hec hEc h6 h7 h5
  have hst : E ∉ pre.stageCuts := fun h => hU (stageCuts_sub_clrCuts h)
  unfold clrDec
  rw [recFull_of_hasRec (hrec E hE hst)]
  exact congrArg (fun d : GapBIn.HeatDecision H.L => (d.V, d.F)) key

end One

/-! ## Installed and failed sets of the stored run -/

section Sets

variable {sch : (s : Fin H.m) → GapA.Exec.SweepSchedule P H (FullOmega H.L H.m PrivCoord PrivVal) s.val}
  {D : RunLoc sch} (hD : RunLocOK D P.u P.v) {s : Fin H.m} {B0 : ℕ} {C0 : ℝ}
  (hcl : D.clear s = clearLoc P H PrivCoord PrivVal B0 C0 s)
  {ω : FullOmega H.L H.m PrivCoord PrivVal} {p : Pr H} (hp : NodeConst p.1 p.2)
  {pre : StageTransitionOutput P H (fullOmegaTrueSign ω) s.val}
  (hrec : ∀ E ∈ Ioo P.u P.v, E ∉ pre.stageCuts → HasRec (pre.nextState E) ((midPair D P.u P.v ω s p).2 E))
  {E : ℝ} (hE : E ∈ Ioo P.u P.v)

include hD hcl hp hrec hE

/-- The energy is off the cuts of the stored clearing step. -/
theorem clearCuts_off (hU : E ∉ clrCuts pre (nodeOf s (midPair D P.u P.v ω s p).1) B0) (c : Torus3D H.L) :
    E ∉ ancCuts (clearLayer (D.clear s)) ω (midPair D P.u P.v ω s p).1 (midPair D P.u P.v ω s p).2 c := by
  rw [hcl]
  exact ancCuts_off_clrCuts (midPair_const ω hD s hp) hrec B0 C0 hE hU c

variable [Fintype PrivCoord] [DecidableEq PrivCoord] [∀ c, Fintype (PrivVal c)]
  [∀ c, DecidableEq (PrivVal c)]

/-- **The installed and failed sets of the stored run are `clrV`, `clrF`.** -/
theorem clearVF_eq {U : Finset ℝ} (hsub : clrCuts pre (nodeOf s (midPair D P.u P.v ω s p).1) B0 ⊆ U)
    (hU : E ∉ U) :
    clearV D P.u P.v ω s p E = clrV pre (nodeOf s (midPair D P.u P.v ω s p).1) B0 C0 U E ∧
    clearF D P.u P.v ω s p E = clrF pre (nodeOf s (midPair D P.u P.v ω s p).1) B0 C0 U E := by
  have hm := midPair_const ω hD s hp
  have hrc := recConst_of_rec hm hrec
  have key := ancDec_eq_clrDec hm hrec B0 C0 hE fun h => hU (hsub h)
  rw [clrV_eq hrc hsub hE hU, clrF_eq hrc hsub hE hU]
  unfold clearV clearF
  rw [hcl]
  exact ⟨congrArg _ (funext fun y => congrArg Prod.fst (key y)),
    congrArg _ (funext fun y => congrArg Prod.snd (key y))⟩

end Sets

end

end Anderson3D.GapA.Sched
